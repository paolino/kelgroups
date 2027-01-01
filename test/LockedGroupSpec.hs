{-# LANGUAGE RecordWildCards #-}

{- |
Module      : LockedGroupSpec
Description : Groups whose content the server cannot read
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

Everybody is played by the program an honest member runs, on what the server
has; who cheats signs something else by hand. The application is a list of
words, and refuses the word @no@.
-}
module LockedGroupSpec
    ( spec

      -- * The world of these stories
    , wordsSaid
    , World (..)
    , Cast (..)
    , cast
    , ok
    , chainOf
    , Changed (..)
    , changed
    , reader
    , reads'
    , hears
    , made
    , signs
    , writes
    , does
    , says
    , removes
    , promotes
    , replacesKey
    , groupMembers'
    , Doing
    , doing
    , oneMore
    ) where

import Data.Aeson (Value (..), object, parseJSON, toJSON, (.=))
import Data.Aeson.Types (parseMaybe)
import Data.Bifunctor (second)
import Data.ByteArray (convert)
import Data.ByteArray.Encoding
    ( Base (Base64URLUnpadded)
    , convertToBase
    )
import Data.ByteString qualified as B
import Data.Either (isRight)
import Data.Foldable (for_)
import Data.List (sort)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust, fromMaybe, isJust, listToMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import GroupFixtures (actWith, testKey)
import KelGroups.Address (address)
import KelGroups.App
import KelGroups.Copy
    ( How (..)
    , Started (..)
    , copyOf
    , startGroup
    )
import KelGroups.Group hiding (Chain, head)
import KelGroups.Group qualified as Group
import KelGroups.Kel (currentKeys, replayKel, rotate)
import KelGroups.Locked
    ( GroupKey
    , Recipe (..)
    , checkedName
    , groupKey
    , recipe
    )
import KelGroups.Reading
import KelGroups.Replay (From (Founding), lineOf)
import Keri.Crypto.Ed25519 (KeyPair (..))
import Keri.Event
    ( Event (Inception)
    , InceptionData (keys)
    , eventPrefix
    )
import MemberKelFixtures
import Test.Hspec
    ( Spec
    , describe
    , it
    , shouldBe
    , shouldNotBe
    , shouldSatisfy
    )
import Test.QuickCheck
    ( Gen
    , choose
    , forAllBlind
    , frequency
    , generate
    , vectorOf
    , (===)
    )

-- --------------------------------------------------------
-- People, a server, and an application
-- --------------------------------------------------------

{- | The words said, oldest first, and who is a member. The second version of
the rules takes no word twice.
-}
wordsSaid :: Program ([Text], [Text])
wordsSaid =
    Program
        { start = ([], [])
        , version = \case
            1 -> Just (say False)
            2 -> Just (say True)
            _ -> Nothing
        , print' = T.pack . show
        , save = toJSON
        , load = parseMaybe parseJSON
        }
  where
    say once =
        AppRules
            { appStart = ([], [])
            , appChange = \Happening{change} (ws, ms) -> case change of
                Added x -> (ws, sort (x : ms))
                Removed x -> (ws, filter (/= x) ms)
                _ -> (ws, ms)
            , appJudge = \_ _ _ _ d (ws, ms) -> case d of
                String w
                    | w /= "no" && not (once && w `elem` ws) ->
                        Right (ws <> [w], ms)
                _ -> Left (AppRefusal "notAWord" "It is not taken.")
            }

data World = World
    { server :: Hosted
    , people :: Map Text Chain
    , seeds :: Map Text (Map Text B.ByteString)
    , count :: Int
    -- ^ For keys and nonces, new every time
    , clock :: Integer
    }

data Cast = Cast {anna, bruno, carla :: Text, world :: World}

settings :: Config
settings = Config 4000 4000 (AtLeast 1 2) 1

-- | Three people; Anna founded a group that has a key.
cast :: Gen Cast
cast = do
    a <- startChain <$> genKeySetSized 1 <*> genKeySetSized 1
    let member = startIn (chPrefix a) <$> genKeySetSized 1 <*> genKeySetSized 1
    b <- member
    c <- member
    let w0 =
            World
                { server = Hosted Map.empty Map.empty Map.empty Map.empty Set.empty
                , people = Map.empty
                , seeds = Map.empty
                , count = 1
                , clock = 1000
                }
        w1 = foldr arrives w0 [a, b, c]
        first =
            fromJust $
                found (hostedKels (server w1) Map.! chPrefix a) (new w1)
    pure
        Cast
            { anna = chPrefix a
            , bruno = chPrefix b
            , carla = chPrefix c
            , world = ok (signs (chPrefix a) (Genesis settings testKey) first w1)
            }

-- | The key somebody signs with, as the server has it.
keyOfKel :: World -> Text -> Text
keyOfKel w x
    | Just c <- Map.lookup x (people w) = keyOf c
    | otherwise =
        mconcat (take 1 (fst (currentKeys (hostedKels (server w) Map.! x))))

keyOf :: Chain -> Text
keyOf = \case
    MemberKelFixtures.Chain{chCurrent = KeySet{ksPairs = k : _}} -> pubKey k
    _ -> error "no keys"

arrives :: Chain -> World -> World
arrives c w =
    knows c $
        w
            { server =
                (server w)
                    { hostedKels =
                        Map.insert
                            (chPrefix c)
                            (ok (replay (chEvents c)))
                            (hostedKels (server w))
                    }
            }
  where
    replay = \case
        e : es -> replayKel e es
        [] -> error "no events"

-- | Somebody keeps their events and the seed of the key they sign with.
knows :: Chain -> World -> World
knows c w =
    w
        { people = Map.insert (chPrefix c) c (people w)
        , seeds = Map.insertWith (<>) (chPrefix c) secrets (seeds w)
        }
  where
    secrets =
        Map.fromList
            [(pubKey k, convert (secretKey k)) | k <- ksPairs (chCurrent c)]

ok :: (Show e) => Either e a -> a
ok = either (error . ("setup refused: " <>) . show) id

new :: World -> Fresh
new World{count} =
    Fresh
        { freshKey = keyNo count
        , freshNonce = B.replicate 24 (fromIntegral count)
        }

keyNo :: Int -> GroupKey
keyNo n = fromJust (groupKey (B.replicate 32 (fromIntegral n)))

chainOf :: World -> Group.Chain
chainOf = snd . fromJust . Map.lookupMin . hostedChains . server

reader :: Text -> World -> Reader
reader who w = Reader who (seeds w Map.! who) Map.empty

reads' :: Text -> World -> Either Stopped (Reading ([Text], [Text]))
reads' who w =
    readChain
        wordsSaid
        (reader who w)
        (hostedKels (server w))
        Set.empty
        (chainOf w)

-- | As 'reads'', by a member who kept these checks
readsWith
    :: Set Text
    -> Text
    -> World
    -> Either Stopped (Reading ([Text], [Text]))
readsWith kept who w =
    readChain
        wordsSaid
        (reader who w)
        (hostedKels (server w))
        kept
        (chainOf w)

keptBy :: Text -> World -> Set Text
keptBy who = either (const Set.empty) readChecked . reads' who

-- | What a reader of the words makes of a history
made
    :: Either Stopped (Reading ([Text], [Text]))
    -> Either Stopped (([Text], [Text]), Bool, [Shown])
made =
    fmap $ \r ->
        (readState r, lastGood r, [s | (_, _, s) <- readShown r])

-- | The words as this member reads them.
hears :: Text -> World -> Either Stopped [Text]
hears who = fmap (fst . readState) . reads' who

-- | What an action is to this member, newest last.
shown :: Text -> World -> [Shown]
shown who = either (const []) (map (\(_, _, s) -> s) . readShown) . reads' who

-- | Signs exactly this, and the server judges it.
signs
    :: Text -> Payload -> Locking -> World -> Either GroupRefusal World
signs who pl locking w@World{server, people, clock} = do
    let place = case (pl, Map.lookupMin (hostedChains server)) of
            (Genesis{}, _) -> Nothing
            (_, found') -> second Group.head <$> found'
        (se, c) = actWith [actionAnchor clock place pl locking] (people Map.! who)
    Admitted{admittedState} <- admit testKey clock server se
    pure
        w
            { server = admittedState
            , count = count w + 1
            , people = Map.insert who c people
            }

-- | What an honest member's program writes.
writes
    :: Text -> Payload -> Maybe Text -> World -> Either Unwritten Locking
writes who pl word w = do
    r <- either (Left . Unread) Right (reads' who w)
    write
        wordsSaid
        (reader who w)
        (hostedKels (server w))
        (chainOf w)
        r
        (new w)
        (Move "" who (clock w) pl)
        (String <$> word)

does :: Text -> Payload -> World -> World
does who pl w = ok (signs who pl (ok (writes who pl Nothing w)) w)

says :: Text -> Text -> World -> World
says who word w =
    ok (signs who Present (ok (writes who Present (Just word) w)) w)

-- | What somebody signs whose program has later rules than 'wordsSaid'.
ahead :: Text -> Payload -> World -> World
ahead who pl w = ok (signs who pl noLocking w)

-- | A removal by the only admin.
removes :: Text -> Text -> World -> World
removes who x w = does who (Approve (Group.head (chainOf p))) p
  where
    p = does who (Propose (Remove x)) w

-- | The first proposes, the second approves, and the third is an admin.
promotes :: Text -> Text -> Text -> World -> World
promotes who other x w = does other (Approve (Group.head (chainOf p))) p
  where
    p = does who (Propose (Grant x)) w

replacesKey :: Text -> KeySet -> World -> World
replacesKey who next w =
    knows c $
        w
            { server =
                (server w)
                    { hostedKels =
                        Map.adjust
                            (ok . (`rotate` se))
                            who
                            (hostedKels (server w))
                    }
            }
  where
    (se, c) = rotateChain next (people w Map.! who)

-- | Signs with keys of the group that are not those in force.
with :: ([Held] -> [Held]) -> Text -> Payload -> World -> World
with other who pl w = ok (signs who pl locked w)
  where
    r = ok (reads' who w)
    locked =
        ok $
            write
                wordsSaid
                (reader who w)
                (hostedKels (server w))
                (chainOf w)
                r{readKeys = other (readKeys r), lastGood = False}
                (new w)
                (Move "" who (clock w) pl)
                Nothing

changes :: World -> [Bool]
changes = map (isJust . keyChange . locking) . chainActions . chainOf

{- | A removal, the change of key an honest member would bring next, and the
histories where he brings it right and with Anna's copy spoiled.
-}
data Changed = Changed
    { gone, good, bad :: World
    , honest, spoiled :: KeyChange
    }

changed :: Cast -> Changed
changed Cast{..} = Changed{..}
  where
    gone =
        removes anna carla
            . says bruno "one"
            . does anna (Add carla)
            . does anna (Add bruno)
            $ world
    honest = fromJust (keyChange (ok (writes bruno Present Nothing gone)))
    spoiled = spoiling anna honest
    bringing c = ok (signs bruno Present noLocking{keyChange = Just c} gone)
    good = bringing honest
    bad = bringing spoiled

spoiling :: Text -> KeyChange -> KeyChange
spoiling who c =
    c
        { keyCopies =
            [ if copyMember x == who then x{copyLocked = nothing} else x
            | x <- keyCopies c
            ]
        }

{- | The last action, the key in force before it, and Bruno's name for its
check.
-}
lastCheck
    :: Cast -> Changed -> World -> KeyChange -> (Action, Maybe Held, Text)
lastCheck Cast{bruno} Changed{gone} w c =
    (a, before, checkTag (hostedKels (server w)) a before c)
  where
    a = last (chainActions (chainOf w))
    before = either (const Nothing) (listToMaybe . readKeys) (reads' bruno gone)

-- | A copy of zeros.
nothing :: Text
nothing = T.replicate 1558 "A"

-- --------------------------------------------------------
-- Stories
-- --------------------------------------------------------

spec :: Spec
spec = describe "a group that has a key" $ do
    it "is read alike by everybody, who came later included" $ do
        Cast{..} <- generate cast
        let w =
                says carla "three"
                    . says anna "two"
                    . does anna (Add carla)
                    . says bruno "one"
                    . does anna (Add bruno)
                    . says anna "zero"
                    $ world
        for_ [anna, bruno, carla] $ \who ->
            hears who w `shouldBe` Right ["zero", "one", "two", "three"]
        -- a new key comes with each arrival, and with nothing else
        changes w `shouldBe` [True, False, True, False, True, False, False]

    it "tells the server nothing of what is said" $ do
        Cast{..} <- generate cast
        let w = says anna "strawberries" world
            wire =
                T.pack (show [(payload a, locking a) | a <- chainActions (chainOf w)])
        wire `shouldSatisfy` (not . ("strawberries" `T.isInfixOf`))
        [payload a | a <- drop 1 (chainActions (chainOf w))]
            `shouldBe` [Present]

    it "comes to another server, a key replaced while it waits too" $ do
        Cast{..} <- generate cast
        next <- generate (genKeySetSized 1)
        let two = says bruno "one" . does anna (Add bruno) $ world
            here = either (error . show) id (address "there.example")
            copy =
                fromJust . copyOf (server two) $
                    Group.chainId (chainOf two)
            empty = Hosted Map.empty Map.empty Map.empty Map.empty Set.empty
            waiting =
                two
                    { server =
                        startedHosted . ok $
                            startGroup
                                testKey
                                (clock two)
                                (Just here)
                                Continue
                                empty
                                copy
                    }
            turned = replacesKey bruno next waiting
            flown =
                ok $
                    signs
                        anna
                        (Come here testKey)
                        (ok (writes anna (Come here testKey) Nothing turned))
                        turned
        hostedWaits (server flown) `shouldBe` Map.empty
        -- what was said is still read, and the next action brings a new key
        hears anna flown `shouldBe` Right ["one"]
        let old =
                (ok (writes anna Present (Just "two") flown))
                    { keyChange = Nothing
                    }
        either Just (const Nothing) (signs anna Present old flown)
            `shouldBe` Just KeyNeeded
        hears anna (says anna "two" flown) `shouldBe` Right ["one", "two"]

    it "gives nothing new to who was removed" $ do
        Cast{..} <- generate cast
        let before = says bruno "one" . does anna (Add bruno) $ world
            gone = removes anna bruno before
            after = says anna "two" gone
        hears anna after `shouldBe` Right ["one", "two"]
        -- the key they have is not the one in use
        let newest who w =
                either
                    (const Nothing)
                    (Just . heldAt)
                    (reads' who w >>= maybe (Left NoKeyYet) Right . listToMaybe . readKeys)
        newest anna after `shouldBe` Just (Group.head (chainOf after))
        hears bruno after `shouldBe` Left NoKeyYet

    it "asks for a new key exactly when others should read" $ do
        Cast{..} <- generate cast
        next <- generate (genKeySetSized 1)
        let two = does anna (Add bruno) world
            old who w = (ok (writes who Present (Just "word") w)){keyChange = Nothing}
            refuses why w l =
                either Just (const Nothing) (signs anna Present l w)
                    `shouldBe` Just why
        -- after a removal and after a replaced key
        for_ [removes anna bruno two, replacesKey bruno next two] $ \w -> do
            refuses KeyNeeded w (old anna w)
            let honest = ok (writes anna Present (Just "word") w)
            honest `shouldSatisfy` (isJust . keyChange)
            hears anna (ok (signs anna Present honest w))
                `shouldBe` Right ["word"]
        -- the newcomer must have a copy in the action that lets them in
        either
            Just
            (const Nothing)
            (signs anna (Add bruno) (old anna world) world)
            `shouldBe` Just KeyNeeded
        -- copies for others than those who should read
        let c = fromJust (keyChange (ok (writes anna (Add bruno) Nothing world)))
            without l = noLocking{keyChange = Just l}
        refuses
            KeyNotForThem
            two
            (without c{keyCopies = take 1 (keyCopies c)})
        refuses KeyNotForThem world (without c)
        refuses KeyNotForThem (replacesKey bruno next two) (without c)

    it "takes nothing for the application that everybody can read" $ do
        Cast{..} <- generate cast
        either
            Just
            (const Nothing)
            (signs anna (App (String "hello")) noLocking world)
            `shouldBe` Just InClear

    it "goes on when somebody writes a wrong key" $ do
        Cast{..} <- generate cast
        let gone = removes anna carla three
            three =
                says bruno "one" . does anna (Add carla) . does anna (Add bruno) $
                    world
            honest = fromJust (keyChange (ok (writes bruno Present Nothing gone)))
            spoiled =
                honest
                    { keyCopies =
                        [ if copyMember x == anna
                            then x{copyLocked = nothing}
                            else x
                        | x <- keyCopies honest
                        ]
                    }
            -- the server cannot tell
            bad = ok (signs bruno Present noLocking{keyChange = Just spoiled} gone)
            on = says anna "two" bad
        (lastGood <$> reads' anna bad) `shouldBe` Right False
        (lastGood <$> reads' bruno bad) `shouldBe` Right False
        for_ [anna, bruno] $ \who -> hears who on `shouldBe` Right ["one", "two"]
        last (changes on) `shouldBe` True

    it "names each change of key it found right, and not a wrong one" $ do
        cast'@Cast{..} <- generate cast
        let Changed{..} = changed cast'
        Set.size (keptBy bruno gone)
            `shouldBe` length (filter id (changes gone))
        keptBy bruno bad `shouldBe` keptBy bruno gone
        Set.size (keptBy bruno good)
            `shouldBe` length (filter id (changes good))
        made (readsWith (keptBy bruno good) bruno good)
            `shouldBe` made (reads' bruno good)

    it "makes no copies for a change whose check it kept" $ do
        cast'@Cast{..} <- generate cast
        let w@Changed{..} = changed cast'
            (_, _, tag) = lastCheck cast' w bad spoiled
        -- the name of a wrong one, which no program keeps: it shows that
        -- the copies are not looked at
        (lastGood <$> reads' bruno bad) `shouldBe` Right False
        (lastGood <$> readsWith (Set.singleton tag) bruno bad)
            `shouldBe` Right True

    it "finds a wrong copy although it kept the check of the right one" $ do
        cast'@Cast{..} <- generate cast
        let Changed{..} = changed cast'
        (lastGood <$> readsWith (keptBy bruno good) bruno bad)
            `shouldBe` Right False

    it "makes the copies again for a member with another key" $ do
        cast'@Cast{..} <- generate cast
        let Changed{..} = changed cast'
            kels = hostedKels (server good)
            other =
                good
                    { server =
                        (server good)
                            { hostedKels =
                                Map.insert anna (kels Map.! carla) kels
                            }
                    }
        -- every change had a copy for her, so not one is right with it
        (lastGood <$> readsWith (keptBy bruno good) bruno other)
            `shouldBe` Left NoKeyYet

    it "names a check by all that it reads" $ do
        cast'@Cast{..} <- generate cast
        let w@Changed{..} = changed cast'
            (a, before, tag) = lastCheck cast' w good honest
            kels = hostedKels (server good)
            swapped = Map.insert anna (kels Map.! carla) kels
        isJust before `shouldBe` True
        for_
            [ checkTag kels a{prev = Just "another"} before honest
            , checkTag kels a{gid = "another"} before honest
            , checkTag kels a Nothing honest
            , checkTag swapped a before honest
            , checkTag kels a before spoiled
            , checkTag kels a before honest{keyPrint = "another"}
            , checkTag kels a before honest{keyBack = Nothing}
            , checkTag kels a before honest{keyRecipe = Recipe "another" 1}
            , checkTag kels a before honest{keyRecipe = recipe{recipeNumber = 2}}
            ]
            (`shouldNotBe` tag)

    it "takes in the recipe this program makes copies by" $ do
        cast' <- generate cast
        let w@Changed{..} = changed cast'
            (a, _, _) = lastCheck cast' w good honest
            bare = honest{keyCopies = [], keyBack = Nothing}
            Recipe{recipeName, recipeNumber} = recipe
            byIts = [recipeName, T.pack (show recipeNumber)]
            -- the program's own, then what the change says
            parts =
                byIts
                    <> byIts
                    <> [ actionDigest a
                       , gid a
                       , fromMaybe "" (prev a)
                       , ""
                       , keyPrint honest
                       , ""
                       , ""
                       ]
        checkTag (hostedKels (server good)) a Nothing bare
            `shouldBe` TE.decodeUtf8
                ( convertToBase
                    Base64URLUnpadded
                    (checkedName (map TE.encodeUtf8 parts))
                )

    it "gives back no name that is not of this history" $ do
        cast'@Cast{..} <- generate cast
        let Changed{..} = changed cast'
            foreign' = Set.singleton "a name from another history"
        readChecked
            <$> readsWith (keptBy bruno good <> foreign') bruno good
            `shouldBe` Right (keptBy bruno good)

    it "holds its reader to the print of the key, kept check or not" $ do
        cast'@Cast{..} <- generate cast
        let w@Changed{..} = changed cast'
            misnamed = honest{keyPrint = T.replicate 43 "A"}
            lying = ok (signs bruno Present noLocking{keyChange = Just misnamed} gone)
            (_, _, tag) = lastCheck cast' w lying misnamed
        (lastGood <$> readsWith (Set.singleton tag) bruno lying)
            `shouldBe` Right False

    it "loses only time to a list it cannot use" $ do
        cast'@Cast{..} <- generate cast
        let Changed{..} = changed cast'
            junk = Set.fromList ["", "nothing of this kind", T.replicate 43 "A"]
        for_ [good, bad] $ \w ->
            made (readsWith junk bruno w) `shouldBe` made (reads' bruno w)

    it "puts right who was told wrong when they came in, at the next key" $ do
        Cast{..} <- generate cast
        let two = says bruno "one" . does anna (Add bruno) . says anna "zero" $ world
            everybody = [anna, bruno, carla]
            alike who w = for_ who $ \x -> hears x w `shouldBe` hears bruno w
        -- Anna lets Carla in with a key that goes on from none, or from the one
        -- before the last: both leave out what the others have
        for_ [drop 1, const []] $ \left -> do
            let came = with left anna (Add carla) two
                on = says bruno "two" came
                later = says anna "five" . says bruno "four" . says carla "three" $ on
            hears carla came `shouldSatisfy` (/= hears bruno came)
            alike everybody on
            hears carla later
                `shouldBe` Right ["zero", "one", "two", "three", "four", "five"]
            -- and nobody misleads her after
            alike everybody (with left anna Present later)
        -- the same for who reads with a new key of theirs only
        next <- generate (genKeySetSized 1)
        let replaced = replacesKey anna next (does anna (Add carla) two)
            newest = keyOf (people replaced Map.! anna)
            only =
                replaced
                    { seeds =
                        Map.adjust
                            (Map.filterWithKey (\k _ -> k == newest))
                            anna
                            (seeds replaced)
                    }
        alike [anna, carla] $
            says anna "three" . says carla "two" $
                with (drop 1) bruno Present only

    it "counts the admins who signed for a newcomer's keys" $ do
        Cast{..} <- generate cast
        let two =
                promotes anna anna bruno . does anna (Add bruno) . says anna "zero" $
                    world
            count' who w =
                either (const Nothing) readCountersigned (reads' who w)
            signs' who w =
                (\c -> (signedBy c, enoughSigned c)) <$> count' who w
            right = does anna (Add carla) two
            wrong = with (drop 1) anna (Add carla) two
        -- who founded the group was handed nothing
        count' anna two `shouldBe` Nothing
        -- one of two is not more than half; whatever the other one does counts
        count' carla right
            `shouldBe` Just (Countersigned anna [anna] [bruno] False)
        signs' carla (says anna "again" right)
            `shouldBe` Just ([anna], False)
        signs' carla (says carla "me too" right)
            `shouldBe` Just ([anna], False)
        for_ [does bruno Present, says bruno "one"] $ \next ->
            count' carla (next right)
                `shouldBe` Just (Countersigned anna [anna, bruno] [] True)
        -- let in wrongly, the other one's next action puts it right, and the
        -- word of who did it wrong is of no use
        signs' carla wrong `shouldBe` Just ([anna], False)
        signs' carla (says bruno "one" wrong) `shouldBe` Just ([bruno], False)
        signs' carla (says anna "two" (says bruno "one" wrong))
            `shouldBe` Just ([bruno, anna], True)
        -- enough once is enough: the newcomer is an admin, or a new one comes
        let done = says bruno "one" right
        signs' carla (promotes anna bruno carla done)
            `shouldBe` Just ([anna, bruno], True)
        -- one admin alone is the majority
        signs' bruno (does anna (Add bruno) world)
            `shouldBe` Just ([anna], True)

    -- An ML-KEM key that is none is refused when written ("MemberKelSpec")
    it "goes on with a member whose signing key is no key" $ do
        Cast{..} <- generate cast
        signing <- generate (genKeySetSized 1)
        next <- generate (genKeySetSized 1)
        let spoil d = d{keys = "nokey" : keys d}
            with' = const "nokey"
            founder = object ["t" .= ("join" :: Text), "group" .= anna]
            event =
                resaid . mapInception spoil $
                    inceptionFor [founder] signing next
            who = eventPrefix event
            -- After what was put before the real key
            at = case event of
                Inception d -> length (keys d) - 1
                _ -> 0
            kel =
                ok
                    (replayKel (signIdx (map (at,) (take 1 (ksPairs signing))) event) [])
            two = does anna (Add bruno) world
            here =
                two
                    { server =
                        (server two)
                            { hostedKels = Map.insert who kel (hostedKels (server two))
                            }
                    }
            honest = fromJust (keyChange (ok (writes anna (Add carla) Nothing here)))
            forged =
                honest
                    { keyCopies =
                        [ KeyCopy
                            x
                            (if x == who then with' (keyOfKel here x) else keyOfKel here x)
                            nothing
                        | x <- sort [anna, bruno, who]
                        ]
                    }
            inside =
                ok (signs anna (Add who) noLocking{keyChange = Just forged} here)
            -- an honest program does not let them in
            refused = either Just (const Nothing) (writes anna (Add who) Nothing here)
        refused `shouldBe` Just (NoCopyFor [who])
        for_ [anna, bruno] $ \x ->
            hears x (says bruno "one" inside) `shouldBe` Right ["one"]
        sort (groupMembers' (removes anna who inside))
            `shouldBe` sort [anna, bruno]

    it "takes a change of key of the recipe it knows, and of its size" $ do
        Cast{..} <- generate cast
        let honest = fromJust (keyChange (ok (writes anna (Add bruno) Nothing world)))
            signed c =
                either Just (const Nothing) $
                    signs anna (Add bruno) noLocking{keyChange = Just c} world
            sized n =
                honest
                    { keyCopies =
                        [x{copyLocked = T.replicate n "A"} | x <- keyCopies honest]
                    }
            notRead = \case
                Just (NotAGroupAction _) -> True
                _ -> False
        keyRecipe honest `shouldBe` recipe
        signed honest `shouldBe` Nothing
        for_
            [ Recipe (recipeName recipe) 2
            , Recipe (recipeName recipe) 0
            , Recipe "x25519" (recipeNumber recipe)
            ]
            $ \other ->
                signed honest{keyRecipe = other}
                    `shouldBe` Just UnknownRecipe
        -- one lock only, and one byte more or less than two
        for_ [107, 1556, 1559] $ \n ->
            signed (sized n) `shouldSatisfy` notRead

    it "records a move that came by waiting" $ do
        Cast{..} <- generate cast
        let vote m w =
                let p = does anna (Propose m) w
                in  does anna (Approve (Group.head (chainOf p))) p
            there = ok (address "gas.example.org")
            -- Bruno, an admin, is silent by then
            waiting =
                (vote (MoveTo there testKey) two{clock = 6000}){clock = 7000}
            two = vote (Grant bruno) . does anna (Add bruno) $ world
            recorded = place . Group.chainGroup . chainOf
        recorded (does anna Present waiting) `shouldBe` Nothing
        recorded (does anna Present waiting{clock = 11000})
            `shouldBe` Just there

    it "counts for nothing what breaks the rules, alike for everybody" $ do
        Cast{..} <- generate cast
        let two = says bruno "one" . does anna (Add bruno) $ world
            -- Bruno's program is another one, that signs anything
            anything =
                wordsSaid
                    { version = const (Just (loose (fromJust (version wordsSaid 1))))
                    }
            loose r = r{appJudge = \_ _ _ _ _ s -> Right s}
            forced prog w =
                ok $ do
                    r <- either (Left . Unread) Right (reads' bruno w)
                    write
                        prog
                        (reader bruno w)
                        (hostedKels (server w))
                        (chainOf w)
                        r
                        (new w)
                        (Move "" bruno (clock w) Present)
                        (Just (String "no"))
            refused = ok (signs bruno Present (forced anything two) two)
            blind =
                ok
                    ( signs
                        bruno
                        Present
                        (forced anything{print' = const "else"} refused)
                        refused
                    )
            noise = ok (signs bruno Present noLocking{content = Just "AAAA"} blind)
            on = says anna "two" noise
        for_ [anna, bruno] $ \who -> do
            hears who on `shouldBe` Right ["one", "two"]
            drop 3 (shown who on)
                `shouldBe` [ NotValid (RulesRefused (AppRefusal "notAWord" "It is not taken."))
                           , NotValid SawOther
                           , NotValid NotReadable
                           , Counted
                           ]
        -- an honest program does not sign it
        either Just (const Nothing) (writes bruno Present (Just "no") on)
            `shouldBe` Just (Refused (AppRefusal "notAWord" "It is not taken."))

    it "tells the application the time, to the writer and to every reader" $ do
        Cast{..} <- generate cast
        let closes = 1100
            -- words are taken up to an instant
            dated =
                wordsSaid
                    { version = fmap untilThen . version wordsSaid
                    }
            untilThen r =
                r
                    { appJudge = \t th view who d s ->
                        if t > closes
                            then Left closed
                            else appJudge r t th view who d s
                    }
            closed = AppRefusal "closed" "Too late."
            writeWith prog word t w = do
                r <-
                    either (Left . Unread) Right $
                        readChain
                            prog
                            (reader bruno w)
                            (hostedKels (server w))
                            Set.empty
                            (chainOf w)
                write
                    prog
                    (reader bruno w)
                    (hostedKels (server w))
                    (chainOf w)
                    r
                    (new w)
                    (Move "" bruno t Present)
                    (Just (String word))
            -- a program that asks no time puts a late word in the history
            put word t w =
                ok $
                    signs
                        bruno
                        Present
                        (ok (writeWith wordsSaid word t w))
                        w{clock = t}
            two = does anna (Add bruno) world
            on = put "out" (closes + 1) (put "in" closes two)
            read' =
                readChain
                    dated
                    (reader anna on)
                    (hostedKels (server on))
                    Set.empty
                    (chainOf on)
        either Just (const Nothing) (writeWith dated "in" closes two)
            `shouldBe` Nothing
        either Just (const Nothing) (writeWith dated "out" (closes + 1) two)
            `shouldBe` Just (Refused closed)
        fmap (fst . readState) read' `shouldBe` Right ["in"]
        drop 2 . map (\(_, _, s) -> s) . readShown <$> read'
            `shouldBe` Right [Counted, NotValid (RulesRefused closed)]

    it "changes the rules by a vote, from that point on" $ do
        Cast{..} <- generate cast
        let twice = says anna "one" . says anna "one" $ world
            to by n w =
                let p = by anna (Propose (Configure settings{rulesVersion = n})) w
                in  by anna (Approve (Group.head (chainOf p))) p
            newer = to does 2 twice
        hears anna newer `shouldBe` Right ["one", "one"]
        either Just (const Nothing) (writes anna Present (Just "one") newer)
            `shouldBe` Just (Refused (AppRefusal "notAWord" "It is not taken."))
        -- a program that has not the new version says so, and shows nothing
        let third = to ahead 3 newer
            beyond = ok (signs anna Present noLocking third)
        hears anna third `shouldBe` Right ["one", "one"]
        hears anna beyond
            `shouldBe` Left (TooOld 3 (Group.head (chainOf beyond)))
        writes anna Present Nothing third
            `shouldBe` Left (Unread (TooOld 3 (Group.head (chainOf third))))
        -- nor what it all looks like later
        let later w = readAt wordsSaid 9000 <$> reads' anna w
        fmap (fmap snd) (later newer)
            `shouldBe` Right (Just (["one", "one"], [anna]))
        fmap (fmap snd) (later third) `shouldBe` Right Nothing
        -- nor when it comes into force only by a wait
        let voted = does anna (Add bruno) world
            granted = to' does (Grant bruno) voted
            to' by m w =
                let p = by anna (Propose m) w
                in  by anna (Approve (Group.head (chainOf p))) p
            slow =
                to' ahead (Configure settings{rulesVersion = 3}) granted{clock = 6000}
        fmap (fmap snd) (readAt wordsSaid 7000 <$> reads' anna slow)
            `shouldBe` Right (Just ([], sort [anna, bruno]))
        fmap (fmap snd) (readAt wordsSaid 30000 <$> reads' anna slow)
            `shouldBe` Right Nothing
        either
            Just
            (const Nothing)
            (signs anna (Propose (Configure settings)) noLocking newer)
            `shouldBe` Just OlderRules

    it "signs nothing that asks for rules this program has not" $ do
        Cast{..} <- generate cast
        let asks n = Propose (Configure settings{rulesVersion = n})
            proposed n = ahead anna (asks n) world
            yes w = Approve (Group.head (chainOf w))
            wrote p w = either Just (const Nothing) (writes anna p Nothing w)
        wrote (asks 2) world `shouldBe` Nothing
        wrote (asks 3) world `shouldBe` Just (AsksForRules 3)
        wrote (yes (proposed 2)) (proposed 2) `shouldBe` Nothing
        -- nor approves what another program proposed
        wrote (yes (proposed 3)) (proposed 3) `shouldBe` Just (AsksForRules 3)
        -- but says no to nobody else's question, and goes on beside it
        wrote Present (proposed 3) `shouldBe` Nothing

    it "is the same after its server starts it again from what was signed" $ do
        Cast{..} <- generate cast
        next <- generate (genKeySetSized 1)
        let w =
                says bruno "two"
                    . replacesKey bruno next
                    . says bruno "one"
                    . does anna (Add bruno)
                    $ world
            again = case chainActions (chainOf w) of
                g : rest -> chainFrom (`Map.lookup` hostedKels (server w)) g rest
                [] -> error "no actions"
        either (error . show . snd) id again `shouldBe` chainOf w
        -- and for a member, from the histories a server gives them
        lineOf Founding (hostedKels (server w)) anna (Group.head (chainOf w))
            `shouldBe` Right (chainOf w)
        lineOf
            Founding
            (Map.delete bruno (hostedKels (server w)))
            anna
            (Group.head (chainOf w))
            `shouldSatisfy` either (const True) (const False)

    it
        "is read alike after any run of comings, goings, new and wrong keys and words"
        $ forAllBlind ((,) <$> cast <*> (choose (0, 14) >>= (`vectorOf` doing)))
        $ \(Cast{..}, steps) ->
            let run = foldl (oneMore anna [bruno, carla])
                half = run world (take (length steps `div` 2) steps)
                -- Anna is never deceived, and signs last
                w = says anna "last" $ run world steps
                ms = groupMembers' w
                -- with what was kept on the way, the same is read
                again m = made (readsWith (keptBy m half) m w)
            in  (map (`hears` w) ms, map again ms)
                    === ( map (const (hears anna w)) ms
                        , map (\m -> made (reads' m w)) ms
                        )

groupMembers' :: World -> [Text]
groupMembers' = members . groupRoster . chainGroup . chainOf

-- | Something that happens in a group of three.
type Doing = (Int, Int, Int, KeySet)

doing :: Gen Doing
doing =
    (,,,)
        <$> frequency
            [(4, pure 0), (2, pure 1), (1, pure 2), (2, pure 3), (2, pure 4)]
        <*> choose (0, 1)
        <*> choose (0, 255)
        <*> genKeySetSized 1

-- | It happens, with this admin and these two others.
oneMore :: Text -> [Text] -> World -> Doing -> World
oneMore boss others w (kind, i, n, next) = case kind of
    0
        | x `elem` able -> says x (T.pack (show n)) w
        | otherwise -> says boss (T.pack (show n)) w
    1
        | x `elem` groupMembers' w -> removes boss x w
        | otherwise -> does boss (Add x) w
    2 -> replacesKey x next w
    4
        | x `elem` able -> with left x Present w
        | x `elem` groupMembers' w -> w
        | otherwise -> with left boss (Add x) w
    _ -> says boss (T.pack (show n)) w
  where
    x = others !! i
    left = if even n then drop 1 else const []
    -- Who has only a wrong copy of the key writes nothing
    able = [m | m <- groupMembers' w, isRight (hears m w)]
