{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.Server
Description : HTTP server for kelgroups (WAI application)
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

WAI application over the member KEL store: @POST /kel@ hosts and
extends member KELs, @POST /actions@ admits group actions, and the
reads answer only those who may see them.

A reader asks for a challenge with @POST /challenges@, signs it
("KelGroups.ReadProof") and sends it to @POST /sessions@, which answers
a session; reads send it back as @Authorization: Bearer <session>@.

* @GET /kel/<prefix>[?after=<sn>]@: an identity's own KEL, whole or
  the events after a sequence number, for that identity.
* @GET /server@: the key this server signs with, for anybody, also for a
  page of another server.
* @GET /groups/<gid>@: the group index (its head and the KEL tips of
  everyone who signed an action of the group or was added to it) and the
  group as of its last action, for a current member.
* @GET /groups/<gid>/kel/<prefix>[?after=<sn>]@: the history of one of
  those identities, whole, for a current member of the group.
* @POST /groups/<gid>/news@: the group index with what a current member has
  not yet of those histories, in one answer.
* @GET /groups/<gid>/checkpoint@: the latest checkpoint the admins have signed
  for ("KelGroups.Checkpoint"), for a current member; null when there is none.
  Any of them sends one with @POST@. The history stays whole beside it.

Histories are read from the disk and sent as they are read.

The reads are not evidence; a client re-checks every event it fetches.
Every refusal answers its status and
@{"error": <class>, "detail": <text>}@ and stores nothing. Somebody who
may not read a group, or act in it, gets the same answer whether it
exists or not.

What the server says of a group, as the answer to an action and to a reading
of @GET /groups/<gid>@, it also signs ("KelGroups.Said"):
@"said": {"key": <key>, "text": <text>, "signature": <signature>}@.
-}
module KelGroups.Server
    ( kelApp
    ) where

import Control.Monad (forM_, guard, when)
import Data.Aeson
    ( Value (..)
    , eitherDecode
    , encode
    , object
    , toEncoding
    , withObject
    , (.!=)
    , (.:)
    , (.:?)
    , (.=)
    )
import Data.Aeson.Encoding qualified as Encoding
import Data.Aeson.Key qualified as Key
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types (Pair, Parser, parseEither)
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Builder (Builder)
import Data.Functor ((<&>))
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import KelGroups.Access
    ( Access
    , Reader (..)
    , issueChallenge
    , openSession
    , ownName
    , redeemChallenge
    , sessionReader
    , standingChallenge
    )
import KelGroups.Address (address, addressText)
import KelGroups.App (AppRefusal (..))
import KelGroups.Checkpoint
    ( Checkpoint (..)
    , Unfit (..)
    , decodeCheckpoint
    , encodeCheckpoint
    )
import KelGroups.Copy
    ( Copy (..)
    , How (Continue)
    , StartRefusal (..)
    , decodeCopy
    )
import KelGroups.Group
    ( Admission (..)
    , Chain
    , Coming (..)
    , Config (..)
    , Group (..)
    , GroupIndex (..)
    , GroupRefusal (..)
    , Hosted (..)
    , Mutation (..)
    , Payload (..)
    , Proposal (..)
    , Roster (..)
    , ThresholdRule (..)
    , chainGroup
    , chainPeople
    , encodePayload
    , groupIndex
    , silentMembers
    , whereItWent
    )
import KelGroups.Kel
    ( KelRefusal (..)
    , MemberKel
    , currentKeys
    , kelPrefix
    , newerKindReason
    , signedByCurrentKey
    )
import KelGroups.Kel qualified as Kel
import KelGroups.Kel.Codec
    ( decodeSignedEvent
    , exactKeys
    )
import KelGroups.Kel.Store
    ( MemberKels
    , Range (..)
    , StoreRefusal (..)
    , asOfNow
    , deliverAction
    , eachOf
    , groupNow
    , heldOut
    , holdOut
    , keysNow
    , newsAfter
    , ownKey
    , personNow
    , pieceNow
    , sayNow
    , startFrom
    , submitMemberEvent
    )
import KelGroups.Pieces (encodeKeyTold)
import KelGroups.ReadProof (readProof)
import KelGroups.Said (Said (..))
import KelGroups.ServerKey (ServerKey, serverKeyText)
import Keri.Event (eventSequenceNumber)
import Keri.Kel (SignedEvent (..))
import Network.HTTP.Types
    ( HeaderName
    , Status
    , hAuthorization
    , hCacheControl
    , hContentType
    , methodGet
    , methodHead
    , mkStatus
    , status200
    , status202
    , status400
    , status401
    , status403
    , status404
    , status409
    , status410
    , status422
    , status429
    )
import Network.Wai
    ( Application
    , Request
    , Response
    , mapResponseHeaders
    , pathInfo
    , queryString
    , requestHeaderHost
    , requestHeaders
    , requestMethod
    , responseLBS
    , responseStream
    , strictRequestBody
    )
import Numeric.Natural (Natural)

{- | The member KEL endpoints, group action admission and the reads of
members. An unmatched GET or HEAD is passed to the optional fallback
application (the static client files), which anybody may read; any
other unmatched request answers 404.
-}
kelApp
    :: Access -> MemberKels s -> Maybe Application -> Application
kelApp access kels mFallback req respond =
    case (requestMethod req, pathInfo req) of
        ("POST", ["kel"]) -> handlePostKel kels req respond
        ("GET", ["kel", pfx]) ->
            handleGetKel access kels pfx req respond
        ("GET", ["server"]) -> respond (serverResponse (ownKey kels))
        ("GET", ["groups", g]) ->
            handleGetGroup access kels g req respond
        ("GET", ["groups", g, "kel", pfx]) ->
            handleGetHistory access kels g pfx req respond
        ("GET", ["groups", g, "checkpoint"]) ->
            handleGetCheckpoint access kels g req respond
        ("POST", ["groups", g, "checkpoint"]) ->
            handlePostCheckpoint access kels g req respond
        ("GET", ["groups", g, "copy"]) ->
            handleGetCopy access kels g req respond
        ("POST", ["groups", g, "news"]) ->
            handlePostNews access kels g req respond
        ("POST", ["groups"]) -> handlePostGroup access kels req respond
        ("POST", ["actions"]) -> handlePostAction kels req respond
        ("POST", ["challenges"]) ->
            handlePostChallenge access req respond
        ("POST", ["sessions"]) ->
            handlePostSession access kels req respond
        _ -> case mFallback of
            Just fallback
                | requestMethod req `elem` [methodGet, methodHead] ->
                    fallback req respond
            _ ->
                respond $
                    responseLBS status404 jsonHeaders $
                        encode $
                            object
                                [ "error" .= ("badRequest" :: Text)
                                , "message" .= ("not found" :: Text)
                                ]

-- --------------------------------------------------------
-- POST /kel, GET /kel/<prefix>
-- --------------------------------------------------------

{- | Submit an inception or a rotation. 200 with the prefix,
sequence number and digest of the accepted event; otherwise the
refusal status of 'refusalStatus', nothing stored.
-}
handlePostKel :: MemberKels s -> Application
handlePostKel kels req respond = do
    body <- strictRequestBody req
    case eitherDecode body >>= decodeSignedEvent of
        Left err ->
            respond $ refusalResponse status400 "notDecodable" (T.pack err)
        Right se -> do
            r <- submitMemberEvent kels se
            respond $ case r of
                Left refusal ->
                    refusalResponse
                        (refusalStatus refusal)
                        (refusalName refusal)
                        (kelRefusalDetail refusal)
                Right kel ->
                    responseLBS status200 jsonHeaders $
                        encode $
                            object
                                [ "prefix" .= kelPrefix kel
                                , "sn" .= eventSequenceNumber (event se)
                                , "digest" .= Kel.tip kel
                                ]

{- | A non-negative 'Int' in canonical decimal, as the thresholds of
"KelGroups.Kel.Codec"; a key without a value is none.
-}
canonicalSn :: Maybe ByteString -> Maybe Int
canonicalSn mv = do
    t <- either (const Nothing) Just . TE.decodeUtf8' =<< mv
    case reads (T.unpack t) :: [(Integer, String)] of
        [(n, "")]
            | n >= 0
            , n <= toInteger (maxBound :: Int)
            , T.pack (show n) == t ->
                Just (fromInteger n)
        _ -> Nothing

-- --------------------------------------------------------
-- The key of the server, and what it signs
-- --------------------------------------------------------

{- | The key, for whoever founds a group here or moves one here: that is
asked from the page of the server the group is on.
-}
serverResponse :: ServerKey -> Response
serverResponse key =
    responseLBS
        status200
        (("Access-Control-Allow-Origin", "*") : jsonHeaders)
        (encode (object ["key" .= serverKeyText key]))

saidField :: Maybe Said -> [Pair]
saidField said =
    [ "said"
        .= object
            [ "key" .= serverKeyText saidKey
            , "text" .= saidText
            , "signature" .= saidSignature
            ]
    | Just Said{saidKey, saidText, saidSignature} <- [said]
    ]

-- --------------------------------------------------------
-- The group as of its last action
-- --------------------------------------------------------

groupFields :: Group -> [Pair]
groupFields
    group@Group{groupRoster, config, proposals, lastTime, acceptedKey, coming} =
        [ "members" .= members groupRoster
        , "admins" .= admins groupRoster
        , "silent" .= silentMembers group
        , "settings" .= settings config
        , "server" .= serverKeyText acceptedKey
        , "proposals" .= map proposal proposals
        , "time" .= lastTime
        , "coming" .= map comer' coming
        ]
      where
        settings Config{silence, wait, threshold, rulesVersion} =
            object $
                [ "silence" .= silence
                , "wait" .= wait
                , "threshold" .= rule threshold
                ]
                    <> ["rules" .= rulesVersion | rulesVersion /= 1]
        comer' Coming{comer, comeTo, comeKey} =
            object
                [ "admin" .= comer
                , "to" .= addressText comeTo
                , "key" .= serverKeyText comeKey
                ]
        rule = \case
            AtLeast n d -> ruled "atLeast" n d
            MoreThan n d -> ruled "moreThan" n d
        ruled t n d =
            object
                ["t" .= (t :: Text), "num" .= n, "den" .= d]
        proposal Proposal{proposalId, proposer, mutation, approvals, due} =
            object
                [ "id" .= proposalId
                , "proposer" .= proposer
                , "mutation" .= mutationOf mutation
                , "approvals" .= approvals
                , "due" .= due
                ]

{- | The wire form of a mutation, as in the anchor of the action that
proposed it.
-}
mutationOf :: Mutation -> Value
mutationOf m = case encodePayload (Propose m) of
    Object o
        | Just inner <- KeyMap.lookup "mutation" o -> inner
    other -> other

-- --------------------------------------------------------
-- POST /actions
-- --------------------------------------------------------

{- | Admit a group action: a signed interaction in the wire form of
@POST /kel@. 200 with the group, its new head, the signer and the
event's sequence number, also for an identical retry; otherwise the
refusal status of 'groupRefusalStatus', nothing stored. With what the server
signs of it, but for an event that is no action signed by its signer.
-}
handlePostAction :: MemberKels s -> Application
handlePostAction kels req respond = do
    body <- strictRequestBody req
    case eitherDecode body >>= decodeSignedEvent of
        Left err ->
            respond $ refusalResponse status400 "notDecodable" (T.pack err)
        Right se -> do
            (r, said) <- deliverAction kels se
            respond $ case r of
                Left refused ->
                    let refusal = withoutExistence refused
                    in  refusalWith
                            (saidField said)
                            (groupRefusalStatus refusal)
                            (groupRefusalName refusal)
                            ( case refusal of
                                -- whoever founds a group learns the key to name
                                KeyOfAnotherServer -> serverKeyText (ownKey kels)
                                _ -> groupRefusalDetail refusal
                            )
                Right adm ->
                    responseLBS status200 jsonHeaders $
                        encode $
                            object $
                                [ "group" .= admittedGroup adm
                                , "head" .= admittedHead adm
                                , "prefix" .= admittedPrefix adm
                                , "sn" .= admittedSn adm
                                ]
                                    <> saidField said

{- | What a refused action answers: a group that does not exist is
answered as one the signer is no member of.
-}
withoutExistence :: GroupRefusal -> GroupRefusal
withoutExistence = \case
    NoSuchGroup -> NotAMember
    refusal -> refusal

-- | HTTP status of a group action refusal (data model D4).
groupRefusalStatus :: GroupRefusal -> Status
groupRefusalStatus = \case
    NotAGroupAction _ -> status400
    KelRefused r -> refusalStatus r
    NoSuchGroup -> status404
    NotAMember -> status403
    PrevNotHead -> status409
    GroupExists -> status409
    TimeBeforeLast -> status409
    TimeAhead -> status422
    TimeTooOld -> status422
    InvalidConfig -> status422
    NotAnAdmin -> status403
    MemberNotHosted -> status404
    MadeForAnotherGroup -> status422
    NotAFounder -> status422
    AlreadyMember -> status409
    TargetNotMember -> status409
    AlreadyAdmin -> status409
    TargetNotAdmin -> status409
    LastAdmin -> status409
    NoSuchProposal -> status404
    AlreadyApproved -> status409
    OwnProposal -> status403
    NotProposer -> status403
    AdminPresent -> status409
    CandidateSilent -> status409
    AlreadyThere -> status409
    AlreadyAccepted -> status409
    WaitingFor _ -> status409
    ServedHere -> status409
    AlreadySaid -> status409
    KeyOfAnotherServer -> status409
    OlderRules -> status409
    RulesNotHere _ -> status409
    NotLocked -> status422
    InClear -> status422
    KeyNeeded -> status409
    KeyNotForThem -> status409
    UnknownRecipe -> status422
    MovedAway _ -> status410
    ApplicationRefused _ -> status422

{- | Stable machine-readable name of a group action refusal; the
application names its own.
-}
groupRefusalName :: GroupRefusal -> Text
groupRefusalName = \case
    NotAGroupAction _ -> "notAGroupAction"
    KelRefused r -> refusalName r
    NoSuchGroup -> "noSuchGroup"
    NotAMember -> "notAMember"
    PrevNotHead -> "prevNotHead"
    GroupExists -> "groupExists"
    TimeBeforeLast -> "timeBeforeLast"
    TimeAhead -> "timeAhead"
    TimeTooOld -> "timeTooOld"
    InvalidConfig -> "invalidConfig"
    NotAnAdmin -> "notAnAdmin"
    MemberNotHosted -> "memberNotHosted"
    MadeForAnotherGroup -> "madeForAnotherGroup"
    NotAFounder -> "notAFounder"
    AlreadyMember -> "alreadyMember"
    TargetNotMember -> "targetNotMember"
    AlreadyAdmin -> "alreadyAdmin"
    TargetNotAdmin -> "targetNotAdmin"
    LastAdmin -> "lastAdmin"
    NoSuchProposal -> "noSuchProposal"
    AlreadyApproved -> "alreadyApproved"
    OwnProposal -> "ownProposal"
    NotProposer -> "notProposer"
    AdminPresent -> "adminPresent"
    CandidateSilent -> "candidateSilent"
    AlreadyThere -> "alreadyThere"
    AlreadyAccepted -> "alreadyAccepted"
    WaitingFor _ -> "waitingForAdmins"
    ServedHere -> "groupIsHere"
    AlreadySaid -> "alreadySaid"
    KeyOfAnotherServer -> "keyOfAnotherServer"
    OlderRules -> "olderRules"
    RulesNotHere _ -> "rulesNotHere"
    NotLocked -> "notLocked"
    InClear -> "inClear"
    KeyNeeded -> "keyNeeded"
    KeyNotForThem -> "keyNotForThem"
    UnknownRecipe -> "unknownRecipe"
    MovedAway _ -> "movedAway"
    ApplicationRefused r -> refusalClass r

-- | What the refusal answers as its detail.
groupRefusalDetail :: GroupRefusal -> Text
groupRefusalDetail = \case
    ApplicationRefused r -> refusalDetail r
    MovedAway a -> addressText a
    WaitingFor a -> addressText a
    KelRefused r -> kelRefusalDetail r
    RulesNotHere v -> T.pack (show v)
    other -> T.pack (show other)

-- | HTTP status of a refusal (data model D4).
refusalStatus :: KelRefusal -> Status
refusalStatus = \case
    Unhosted -> status404
    GroupMovedAway _ -> status410
    TooManyWaiting -> status429
    TooManyAfterRemoval -> status409
    AlreadyHosted -> status409
    NotTipSuccessor -> status409
    ForeignPrefix -> status409
    UnexpectedEventKind _ -> status422
    SaidMismatch -> status422
    PrefixNotSaid -> status422
    InceptionNotFirst -> status422
    NoGroupNamed -> status422
    NoQuantumKey -> status422
    MissingNextCommitment -> status422
    ThresholdOutOfRange -> status422
    WitnessesPresent -> status422
    NotAsKeriWrites -> status422
    CommitmentNotRevealed -> status422
    InvalidSignatures -> status422
    NewerKind -> status422

-- | Stable machine-readable name of a refusal class.
refusalName :: KelRefusal -> Text
refusalName = \case
    UnexpectedEventKind _ -> "unexpectedEventKind"
    SaidMismatch -> "saidMismatch"
    PrefixNotSaid -> "prefixNotSaid"
    InceptionNotFirst -> "inceptionNotFirst"
    NoGroupNamed -> "noGroupNamed"
    NoQuantumKey -> "noQuantumKey"
    MissingNextCommitment -> "missingNextCommitment"
    ThresholdOutOfRange -> "thresholdOutOfRange"
    WitnessesPresent -> "witnessesPresent"
    NotAsKeriWrites -> "notAsKeriWrites"
    ForeignPrefix -> "foreignPrefix"
    NotTipSuccessor -> "notTipSuccessor"
    CommitmentNotRevealed -> "commitmentNotRevealed"
    InvalidSignatures -> "invalidSignatures"
    NewerKind -> "newerKind"
    AlreadyHosted -> "alreadyHosted"
    Unhosted -> "unhosted"
    GroupMovedAway _ -> "movedAway"
    TooManyWaiting -> "tooManyWaiting"
    TooManyAfterRemoval -> "tooManyAfterRemoval"

{- | What the refusal answers as its detail: the new address of a moved
group, for a program to follow.
-}
kelRefusalDetail :: KelRefusal -> Text
kelRefusalDetail = \case
    GroupMovedAway a -> addressText a
    NewerKind -> newerKindReason
    other -> T.pack (show other)

-- | @{"error": <class>, "detail": <text>}@.
refusalResponse :: Status -> Text -> Text -> Response
refusalResponse = refusalWith []

-- | The same, with something more.
refusalWith :: [Pair] -> Status -> Text -> Text -> Response
refusalWith more status cls detail =
    responseLBS status jsonHeaders $
        encode $
            object (["error" .= cls, "detail" .= detail] <> more)

-- --------------------------------------------------------
-- Signing in: POST /challenges, POST /sessions
-- --------------------------------------------------------

-- | 200 with a challenge to sign.
handlePostChallenge :: Access -> Application
handlePostChallenge access _ respond = do
    c <- issueChallenge access
    respond $
        responseLBS status200 jsonHeaders $
            encode $
                object ["challenge" .= c]

-- | What a reader sends to open a session.
data Proof = Proof
    { proofReader :: Text
    , proofChallenge :: Text
    , proofSignature :: Text
    }

decodeProof :: Value -> Either String Proof
decodeProof = parseEither $ withObject "proof" $ \o ->
    Proof
        <$> o .: "reader"
        <*> o .: "challenge"
        <*> o .: "signature"

{- | 200 with a session for the reader when the challenge is waiting and
one of the reader's current keys signed 'readProof' of the name the
request was sent to. 421 @wrongServerName@ for a name that is not this
server's: a proof made for another server opens nothing here. 401
@notProven@ otherwise, whatever was wrong.
-}
handlePostSession :: Access -> MemberKels s -> Application
handlePostSession access kels req respond = do
    body <- strictRequestBody req
    case eitherDecode body >>= decodeProof of
        Left err ->
            respond $ refusalResponse status400 "notDecodable" (T.pack err)
        Right proof -> case sentTo req of
            Just host | ownName access host -> do
                session <- signIn access kels host proof
                respond $ case session of
                    Just s ->
                        responseLBS status200 jsonHeaders $
                            encode $
                                object ["session" .= s]
                    Nothing ->
                        refusalResponse
                            status401
                            "notProven"
                            "the challenge is used or over, or it is \
                            \not signed with a current key of the reader"
            _ -> respond wrongServerName

wrongServerName :: Response
wrongServerName =
    refusalResponse
        (mkStatus 421 "Misdirected Request")
        "wrongServerName"
        "this server does not answer to that name"

-- | The host name the request was sent to, in lower case.
sentTo :: Request -> Maybe Text
sentTo req = do
    host <- requestHeaderHost req
    either (const Nothing) (Just . T.toLower) (TE.decodeUtf8' host)

-- | Redeem the challenge and, when the proof holds, open a session.
signIn
    :: Access -> MemberKels s -> Text -> Proof -> IO (Maybe Text)
signIn access kels host Proof{proofReader, proofChallenge, proofSignature} =
    do
        standing <- standingChallenge access proofChallenge
        hosted <- personNow kels proofReader
        case Map.lookup proofReader (hostedKels hosted) of
            Just kel
                | standing
                , signedByCurrentKey
                    kel
                    (readProof host proofReader proofChallenge)
                    proofSignature -> do
                    first <- redeemChallenge access proofChallenge
                    if first
                        then do
                            within <- memberOf kels hosted proofReader (Kel.kelHome kel)
                            Just
                                <$> openSession
                                    access
                                    Reader
                                        { readerPrefix = proofReader
                                        , readerKeys = currentKeys kel
                                        , readerMember = isJust within
                                        }
                        else pure Nothing
            _ -> pure Nothing

-- --------------------------------------------------------
-- Reading: GET /kel/<prefix>, GET /groups/<gid> and its histories
-- --------------------------------------------------------

{- | Answer a read for whoever the session stands for, from the group they are
in as committed at one moment, so that the check and the answer see the same
members and keys.
401 @notSignedIn@ without a session that lasts, or once the reader's
keys are no longer those it signed in with. No answer is to be kept:
the next read is checked again.
-}
reading
    :: Access
    -> MemberKels s
    -> Request
    -> (Response -> IO b)
    -> (Hosted -> Text -> IO Response)
    -> IO b
reading access kels req respond answer =
    readingWith access kels (pure (Nothing, ())) req respond $
        \hosted () -> answer hosted

-- | The same of a group, as committed at one moment.
readingGroup
    :: Access
    -> MemberKels s
    -> Text
    -> Request
    -> (Response -> IO b)
    -> (Hosted -> Text -> IO Response)
    -> IO b
readingGroup access kels g req respond answer =
    readingWith access kels ((,()) . Just <$> groupNow kels g) req respond $
        \hosted () -> answer hosted

{- | The same, from a group read with something more; without any, from the one
the reader is in. A reader of another group is only told that they are not in
this one.
-}
readingWith
    :: Access
    -> MemberKels s
    -> IO (Maybe Hosted, a)
    -> Request
    -> (Response -> IO b)
    -> (Hosted -> a -> Text -> IO Response)
    -> IO b
readingWith access kels now req respond answer = do
    held <- maybe (pure Nothing) (sessionReader access) (bearer req)
    (group, more) <- now
    allowed <- case held of
        Nothing -> pure Nothing
        Just Reader{readerPrefix, readerKeys} -> do
            own <- case group of
                Just hosted
                    | Map.member readerPrefix (hostedKels hosted) -> pure hosted
                _ -> personNow kels readerPrefix
            pure $
                if stillKeys own readerPrefix == Just readerKeys
                    then Just (fromMaybe own group, readerPrefix)
                    else Nothing
    response <- case allowed of
        Just (hosted, reader) -> answer hosted more reader
        Nothing ->
            pure $
                refusalResponse
                    status401
                    "notSignedIn"
                    "sign a new challenge to read"
    respond (noStore response)
  where
    stillKeys hosted pfx =
        currentKeys <$> Map.lookup pfx (hostedKels hosted)

-- | The session of an @Authorization: Bearer@ header.
bearer :: Request -> Maybe Text
bearer req = do
    value <- lookup hAuthorization (requestHeaders req)
    token <- BS.stripPrefix "Bearer " value
    either (const Nothing) Just (TE.decodeUtf8' token)

noStore :: Response -> Response
noStore = mapResponseHeaders ((hCacheControl, "no-store") :)

{- | An identity's own KEL, whole or with @?after=<sn>@ the events whose
@s@ is above @sn@ (none past the tip). 400 @badQuery@ when @after@ is
not a canonical decimal, checked first; 403 @notYourHistory@ for any
other identifier, hosted or not. Other query keys are ignored.
-}
handleGetKel
    :: Access -> MemberKels s -> Text -> Application
handleGetKel access kels pfx req respond =
    withAfter req respond $ \after ->
        reading access kels req respond $ \hosted reader ->
            pure $ case Map.lookup pfx (hostedKels hosted) of
                Just kel
                    | pfx == reader -> events kels after kel
                _ ->
                    refusalResponse
                        status403
                        "notYourHistory"
                        "only its own identity reads a history here"

{- | The group index and what a client must know before signing: 200
with the head; sorted by prefix, every signer of an action of the
group and every identity added to it with the tip of its history as the
reader is shown it; and the group as of its last action: members,
admins, who is silent, the settings, the open proposals with their
deadlines and the time of that action; the address the group has
moved to, null while it is served here; and the head, signed.
-}
handleGetGroup
    :: Access -> MemberKels s -> Text -> Application
handleGetGroup access kels g req respond =
    readingWith access kels (nowWith kels g) req respond $ \hosted (said, point) reader ->
        memberOf kels hosted reader g <&> \case
            Nothing -> notAMember
            Just (chain, _) ->
                responseLBS status200 jsonHeaders . encode . object $
                    indexFields hosted point g chain <> saidField said

{- | A group now, what the server says of it, and the action of the checkpoint it
holds out, all of one moment.
-}
nowWith
    :: MemberKels s -> Text -> IO (Maybe Hosted, (Maybe Said, Maybe Text))
nowWith kels g = do
    (hosted, point, said) <- sayNow kels g
    pure (Just hosted, (said, point))

indexFields :: Hosted -> Maybe Text -> Text -> Chain -> [Pair]
indexFields hosted point g chain =
    [ "head" .= indexHead
    , "kels"
        .= [ object ["prefix" .= pfx, "tip" .= tip]
           | (pfx, tip) <- indexKels
           ]
    , "movedTo" .= (addressText <$> whereItWent hosted g)
    , "waits" .= (addressText <$> Map.lookup g (hostedWaits hosted))
    , "checkpoint" .= point
    ]
        <> groupFields (chainGroup chain)
  where
    GroupIndex{indexHead, indexKels} = groupIndex (hostedKels hosted) chain

{- | The group index, and of every history in it what the reader has not: the
body is @{"have": {<id>: <s of the last event they have>, ..}}@, and whoever
is not named in it is answered whole. All of it is of one moment, and who has
everything is answered nothing but the index. What it is joined to must be
checked as ever: a reader whose events are of another history finds out by that.

With @"most": n@, of a history that has more actions after those only the next n
are answered, and their last as @cut@ ("KelGroups.Pieces"); with @"keys": true@
too, every change of key of the group as @keys@.
-}
handlePostNews :: Access -> MemberKels s -> Text -> Application
handlePostNews access kels g req respond = do
    body <- strictRequestBody req
    case eitherDecode body >>= parseEither had of
        Left err ->
            respond $ refusalResponse status400 "notDecodable" (T.pack err)
        Right (have, most, keys) ->
            readingWith access kels (nowWith kels g) req respond $ \hosted (said, point) reader ->
                memberOf kels hosted reader g >>= \case
                    Nothing -> pure notAMember
                    Just (chain, _) -> do
                        let had' = toInteger <$> have
                            whole = newsAfter had' (peopleOfGroup hosted chain)
                        piece <-
                            maybe
                                (pure Nothing)
                                (pieceNow kels hosted g had' . fromIntegral)
                                most
                        told <-
                            if keys && isJust piece
                                then keysNow kels hosted g reader
                                else pure []
                        let cut (end, _) =
                                ("cut" .= end)
                                    : ["keys" .= map encodeKeyTold told | keys]
                            fields =
                                indexFields hosted point g chain
                                    <> saidField said
                                    <> foldMap cut piece
                        pure . sending $ \send -> do
                            send "{"
                            forM_ fields $ \(k, v) ->
                                send $
                                    Encoding.fromEncoding (toEncoding k)
                                        <> ":"
                                        <> Encoding.fromEncoding (toEncoding v)
                                        <> ","
                            send "\"news\":{"
                            separated send (maybe whole snd piece) $ \range -> do
                                send $
                                    Encoding.fromEncoding (toEncoding (rangeOf range))
                                        <> ":"
                                sendEvents kels send range
                            send "}}"
  where
    had = withObject "news" $ \o -> do
        exactKeys
            "news"
            ("have" : filter ((`KeyMap.member` o) . Key.fromText) ["most", "keys"])
            o
        (,,)
            <$> (o .: "have" :: Parser (Map.Map Text Natural))
            <*> (o .:? "most" >>= traverse some)
            <*> o .:? "keys" .!= False
    -- of a history this long no number is ever asked for
    some n
        | n > 0 && n <= 1000000 = pure (n :: Natural)
        | otherwise = fail "most: from 1 to 1000000"

{- | The history of an identity of the group as a current member reads
it, with @?after=<sn>@ as for one's own. An admin also reads the one of
somebody made to join this group and not let in yet: whoever adds them needs
their key, to lock the group's for them; who is an admin is judged at this
time, since a decision can take effect with no action after it. 403 @notAMember@ for anybody else,
whether the group exists or not; 404 @notInThisGroup@ for any other
identifier, hosted or not.
-}
handleGetHistory
    :: Access -> MemberKels s -> Text -> Text -> Application
handleGetHistory access kels g pfx req respond =
    withAfter req respond $ \after ->
        readingGroup access kels g req respond $ \hosted reader ->
            memberOf kels hosted reader g <&> \case
                Nothing -> notAMember
                Just (chain, group) ->
                    case involvedKel (hostedKels hosted) reader chain group of
                        Just kel ->
                            events kels after kel
                        Nothing ->
                            refusalResponse
                                status404
                                "notInThisGroup"
                                "that identity was never in this group"
  where
    involvedKel kels' reader chain group = do
        kel <- Map.lookup pfx kels'
        guard $
            isJust (lookup pfx (indexKels (groupIndex kels' chain)))
                || ( Kel.kelHome kel == g
                        && reader `elem` admins (groupRoster group)
                   )
        pure kel

-- --------------------------------------------------------
-- Moving: GET /groups/<gid>/copy, POST /groups
-- --------------------------------------------------------

{- | The latest checkpoint the admins have signed for, null when there is none.
403 @notAMember@ for anybody but a current member.
-}
handleGetCheckpoint
    :: Access -> MemberKels s -> Text -> Application
handleGetCheckpoint access kels g req respond =
    readingGroup access kels g req respond $ \hosted reader ->
        memberOf kels hosted reader g >>= \case
            Nothing -> pure notAMember
            Just _ ->
                responseLBS status200 jsonHeaders . encode . fmap encodeCheckpoint
                    <$> heldOut kels g

{- | Hold a checkpoint out to the members, sent by any of them: 200 with the
digest it stands at. 422 @badCheckpoint@ when it is not of the history here, 403
@notVouched@ with who is missing when too few admins have signed for it.
-}
handlePostCheckpoint
    :: Access -> MemberKels s -> Text -> Application
handlePostCheckpoint access kels g req respond = do
    body <- strictRequestBody req
    case eitherDecode body >>= decodeCheckpoint of
        Left err ->
            respond $ refusalResponse status400 "notDecodable" (T.pack err)
        Right c -> do
            held <- maybe (pure Nothing) (sessionReader access) (bearer req)
            hosted <- groupNow kels g
            -- who may not read the group learns nothing of it
            member <- case held of
                Just Reader{readerPrefix} -> isJust <$> memberOf kels hosted readerPrefix g
                Nothing -> pure False
            taken <- if member then Just <$> holdOut kels g c else pure Nothing
            readingGroup access kels g req respond $ \now reader ->
                memberOf kels now reader g <&> \inIt -> case inIt *> taken of
                    Nothing -> notAMember
                    Just (Right ()) ->
                        responseLBS status200 jsonHeaders $
                            encode (object ["checkpoint" .= pointHead c])
                    Just (Left NotOfThisHistory) ->
                        refusalResponse
                            status422
                            "badCheckpoint"
                            "it is not what the history of the group comes to there"
                    Just (Left (NotSignedBy who)) ->
                        refusalResponse status403 "notVouched" (T.unwords who)

{- | The whole group in one value, as a current member could gather it
from the histories, also after the group has moved. 403 @notAMember@ for
anybody else, whether the group exists or not.
-}
handleGetCopy
    :: Access -> MemberKels s -> Text -> Application
handleGetCopy access kels g req respond =
    readingGroup access kels g req respond $ \hosted reader ->
        memberOf kels hosted reader g <&> \case
            Nothing -> notAMember
            Just (chain, _) -> sending $ \send -> do
                send $
                    "{\"copy\":\"kelgroups 1\",\"group\":"
                        <> Encoding.fromEncoding (toEncoding g)
                        <> ",\"kels\":["
                separated send (newsAfter Map.empty (peopleOfGroup hosted chain)) $
                    sendEvents kels send
                send "]}"

{- | Take a group from its copy, sent by anybody: 200 with its id when its
history ends with the move to this server, under the name the request was
sent to. 421 @wrongServerName@ for a name that is not this server's;
otherwise the refusal status of 'startRefusalStatus', nothing stored.

A copy that does not end here is taken too and answered 202 with the
address it @waits@ at: the group is not served until more than half of all
its admins have said that it comes. Until one of them has, a longer copy
takes its place.
-}
handlePostGroup :: Access -> MemberKels s -> Application
handlePostGroup access kels req respond = do
    body <- strictRequestBody req
    case eitherDecode body >>= decodeCopy of
        Left err ->
            respond $ refusalResponse status400 "notDecodable" (T.pack err)
        Right copy -> case sentTo req of
            Just host | ownName access host -> do
                r <- startFrom kels (rightToMaybe (address host)) Continue copy
                waited <-
                    Map.lookup (copyGroup copy) . hostedWaits
                        <$> groupNow kels (copyGroup copy)
                respond $ case r of
                    Right _ ->
                        responseLBS
                            (maybe status200 (const status202) waited)
                            jsonHeaders
                            $ encode
                            $ object
                            $ ("group" .= copyGroup copy)
                                : [ "waits" .= addressText a
                                  | Just a <- [waited]
                                  ]
                    Left (CopyRefused refusal) ->
                        refusalResponse
                            (startRefusalStatus refusal)
                            (startRefusalName refusal)
                            (startRefusalDetail refusal)
                    Left (AppRefusedCopy _ refusal) ->
                        refusalResponse
                            status422
                            (refusalClass refusal)
                            (refusalDetail refusal)
            _ -> respond wrongServerName
  where
    rightToMaybe = either (const Nothing) Just

-- | HTTP status of the refusal of a copy.
startRefusalStatus :: StartRefusal -> Status
startRefusalStatus = \case
    StillServed -> status409
    SignedToComeHere -> status409
    LacksRecorded -> status409
    BadHistory _ -> status422
    NotOfThisGroup _ -> status422
    Diverges _ -> status409
    BadLine _ -> status422
    CopyAhead -> status422
    NotMovedHere _ -> status403

-- | Stable machine-readable name of the refusal of a copy.
startRefusalName :: StartRefusal -> Text
startRefusalName = \case
    StillServed -> "stillServed"
    SignedToComeHere -> "signedToComeHere"
    LacksRecorded -> "lacksRecorded"
    BadHistory NewerKind -> "newerKind"
    BadHistory _ -> "badHistory"
    NotOfThisGroup _ -> "notOfThisGroup"
    Diverges _ -> "diverges"
    BadLine _ -> "badLine"
    CopyAhead -> "copyAhead"
    NotMovedHere _ -> "notMovedHere"

{- | What the refusal is about: an identity, the reason, or the address the
history moves the group to, empty when it moves it nowhere.
-}
startRefusalDetail :: StartRefusal -> Text
startRefusalDetail = \case
    StillServed -> "the group is served here"
    SignedToComeHere -> "this group already has signatures to come here"
    LacksRecorded ->
        "this copy lacks actions this server has recorded of the group"
    BadHistory r -> kelRefusalDetail r
    NotOfThisGroup pfx -> pfx
    Diverges pfx -> pfx
    BadLine why -> T.pack why
    CopyAhead -> "its last action is ahead of the server's clock"
    NotMovedHere to -> maybe "" addressText to

{- | The chain of a group and the group as it is at this time, to a member of it:
who is in it is judged by the clock, since a decision can take effect with no
action after it.
-}
memberOf
    :: MemberKels s -> Hosted -> Text -> Text -> IO (Maybe (Chain, Group))
memberOf kels hosted reader g =
    case Map.lookup g (hostedChains hosted) of
        Nothing -> pure Nothing
        Just chain -> do
            group <- asOfNow kels hosted g (chainGroup chain)
            pure $
                (chain, group) <$ guard (reader `elem` members (groupRoster group))

{- | Everybody who ever was in a group. A current member reads the whole history
of each, later key replacements included: a person has a separate identity in
each group, so a history holds what that identity did in this one.
-}
peopleOfGroup :: Hosted -> Chain -> [MemberKel]
peopleOfGroup hosted chain =
    Map.elems (Map.restrictKeys (hostedKels hosted) (chainPeople chain))

notAMember :: Response
notAMember =
    refusalResponse
        (groupRefusalStatus NotAMember)
        (groupRefusalName NotAMember)
        (groupRefusalDetail NotAMember)

-- | Continue with @after@, or refuse a query that is not a number.
withAfter
    :: Request
    -> (Response -> IO b)
    -> (Maybe Int -> IO b)
    -> IO b
withAfter req respond continue =
    case traverse canonicalSn (lookup "after" (queryString req)) of
        Nothing ->
            respond $
                refusalResponse
                    status400
                    "badQuery"
                    "after: not a canonical decimal sequence number"
        Just after -> continue after

-- | 200 with the events of a history, or those of them whose @s@ is above @after@.
events :: MemberKels s -> Maybe Int -> MemberKel -> Response
events kels after kel =
    sending $ \send ->
        sendEvents
            kels
            send
            (Range (kelPrefix kel) (fromMaybe (-1) after) (Kel.lastSn kel))

{- | 200 with JSON that is sent as it is read, so that no history is ever whole
in memory. Where something cannot be read any more the answer breaks off.
-}
sending :: ((Builder -> IO ()) -> IO ()) -> Response
sending body =
    responseStream status200 jsonHeaders (\send _ -> body send)

-- | These events as a JSON array, each as it is stored.
sendEvents :: MemberKels s -> (Builder -> IO ()) -> Range -> IO ()
sendEvents kels send range = do
    send "["
    eachOf kels range $ \some ->
        send . mconcat $
            [ (if sn == rangeAfter range + 1 then "" else ",")
                <> "{\"event\":"
                <> TE.encodeUtf8Builder bytes
                <> ",\"signatures\":"
                <> TE.encodeUtf8Builder signed
                <> "}"
            | (sn, bytes, signed) <- some
            ]
    send "]"

-- | Send each, with a comma between one and the next.
separated :: (Builder -> IO ()) -> [a] -> (a -> IO ()) -> IO ()
separated send xs one =
    forM_ (zip (False : repeat True) xs) $ \(later, x) -> do
        when later (send ",")
        one x

-- --------------------------------------------------------
-- Helpers
-- --------------------------------------------------------

jsonHeaders :: [(HeaderName, ByteString)]
jsonHeaders = [(hContentType, "application/json")]
