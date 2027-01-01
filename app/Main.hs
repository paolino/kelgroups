{- |
Module      : Main
Description : kelgroups-server executable
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

Serves "KelGroups.Server" over the member KEL store of one database
file, with the static files of the client as the fallback. It keeps
no application state and accepts any application data. It checks every history
when it starts.

A reader signs the host name the request is sent to, and the server
takes only its own: the names given with @--name@, or without any the
loopback names of its port. A server reached under a public name is
given that name, with the port when the address has one.
-}
module Main (main) where

import Control.Exception (bracket)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Time.Clock.POSIX (getPOSIXTime)
import KelGroups.Access (defaultLimits, newAccess)
import KelGroups.App (noApp)
import KelGroups.Kel.Store
    ( Opening (Checking)
    , closeMemberKels
    , openMemberKels
    )
import KelGroups.Server (kelApp)
import Network.Wai.Application.Static
    ( defaultFileServerSettings
    , staticApp
    )
import Network.Wai.Handler.Warp qualified as Warp
import System.Environment (getArgs)
import Text.Read (readMaybe)

usage :: String
usage =
    unlines
        [ "Usage:"
        , "  kelgroups-server <port> <db> [--name <host[:port]>]..."
        , ""
        , "  --name  a host name readers reach the server under, as in its"
        , "          address; without any, the loopback names of the port"
        ]

main :: IO ()
main = do
    args <- getArgs
    case args of
        portStr : dbPath : rest
            | Just port <- readMaybe portStr
            , Just given <- namesGiven rest ->
                runServer port dbPath $
                    if null given then loopback port else given
        _ -> putStr usage

-- | The values of the @--name@ options, or nothing for anything else.
namesGiven :: [String] -> Maybe [Text]
namesGiven = \case
    [] -> Just []
    "--name" : name : rest -> (T.toLower (T.pack name) :) <$> namesGiven rest
    _ -> Nothing

-- | The loopback names; a browser leaves port 80 out.
loopback :: Int -> [Text]
loopback port = concatMap named ["localhost", "127.0.0.1", "[::1]"]
  where
    named host =
        (host <> ":" <> T.pack (show port)) : [host | port == 80]

runServer :: Int -> FilePath -> [Text] -> IO ()
runServer port dbPath names =
    bracket open closeMemberKels $ \kels -> do
        let fallback =
                staticApp $
                    defaultFileServerSettings "client/kelgroups-trivial/dist"
        access <- newAccess defaultLimits (`elem` names) clock
        putStrLn $
            "Listening on port "
                <> show port
                <> " as "
                <> T.unpack (T.intercalate ", " names)
        Warp.run port (kelApp access kels (Just fallback))
  where
    clock = floor <$> getPOSIXTime
    open = openMemberKels (Checking "kelgroups-server") noApp clock dbPath
