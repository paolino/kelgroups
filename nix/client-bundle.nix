{ pkgs }:
let
  lockFile = builtins.fromJSON (builtins.readFile ../client/spago.lock);

  # Fetch each PureScript package from the registry using spago.lock
  # integrity hashes (SRI sha256, verified against tarballs)
  pursPackages = builtins.mapAttrs
    (name: info:
      pkgs.fetchurl {
        url =
          "https://packages.registry.purescript.org/${name}/${info.version}.tar.gz";
        hash = info.integrity;
      })
    lockFile.packages;

  # Assemble all PureScript packages into a single directory
  pursPackagesDir = pkgs.runCommand "purs-packages" { } (
    "mkdir -p $out\n"
    + builtins.concatStringsSep "\n" (pkgs.lib.mapAttrsToList
      (name: info:
        let tarball = pursPackages.${name};
        in ''
          mkdir -p $out/${name}-${info.version}
          tar xzf ${tarball} -C $out/${name}-${info.version} \
            --strip-components=1
        '')
      lockFile.packages));

  # npm dependencies (FFI runtime deps bundled by esbuild), each at the
  # version and with the hash the npm lock file holds
  npmLock =
    builtins.fromJSON (builtins.readFile ../client/package-lock.json);
  npmPackages = builtins.concatStringsSep "\n" (pkgs.lib.mapAttrsToList
    (path: info:
      let
        tarball = pkgs.fetchurl {
          url = info.resolved;
          hash = info.integrity;
        };
      in ''
        mkdir -p ${path}
        tar xzf ${tarball} -C ${path} --strip-components=1
      '') (removeAttrs npmLock.packages [ "" ]));
in pkgs.stdenvNoCC.mkDerivation {
  name = "kelgroups-client-bundle";
  src = ../client;

  nativeBuildInputs = [ pkgs.purs pkgs.esbuild pkgs.nodejs_20 ];

  buildPhase = ''
    shopt -s globstar

    # Set up node_modules for FFI require() resolution
    ${npmPackages}

    # Compile PureScript (sources + all registry deps)
    purs compile \
      kelgroups-client/src/**/*.purs \
      kelgroups-trivial/src/**/*.purs \
      ${pursPackagesDir}/*/src/**/*.purs

    # Create entry point that imports and calls main
    echo 'import { main } from "./output/Main/index.js"; main();' \
      > entry.mjs

    # Bundle with esbuild (browser app)
    esbuild --bundle entry.mjs \
      --outfile=dist/index.js \
      --platform=browser
  '';

  installPhase = ''
    mkdir -p $out
    cp dist/index.js $out/
    cp kelgroups-trivial/dist/index.html $out/
    cp kelgroups-trivial/dist/style.css $out/
  '';
}
