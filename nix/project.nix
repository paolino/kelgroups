{ pkgs, keri-hs }:
let
  # mlkem 0.2.4.0 is newer than the tools are
  indexState = "2026-12-20T00:00:00Z";
  toolIndexState = "2026-02-01T00:00:00Z";
  project = pkgs.haskell-nix.cabalProject' {
    src = ../.;
    compiler-nix-name = "ghc984";
    index-state = indexState;
    shell = {
      tools = {
        cabal = { index-state = toolIndexState; };
        cabal-fmt = { index-state = toolIndexState; };
        haskell-language-server = {
          index-state = toolIndexState;
        };
        hoogle = { index-state = toolIndexState; };
        fourmolu = { index-state = toolIndexState; };
        hlint = { index-state = toolIndexState; };
      };
      buildInputs = with pkgs; [
        just
        lean4
        nixfmt-classic
        python3
        python3Packages.mkdocs-material
        uv
        purs
        spago-unstable
        purs-tidy-bin.purs-tidy-0_10_0
        esbuild
        nodejs_20
        (writeShellScriptBin "haskell-language-server-wrapper" ''
          exec haskell-language-server "$@"
        '')
      ];
      shellHook = ''
        echo "packages: ${keri-hs}" > cabal.project.local
      '';
    };
    cabalProjectLocal = ''
      packages: ${keri-hs}
    '';
  };
  flake = project.flake { };
  ciShell = (pkgs.haskell-nix.cabalProject' {
    src = ../.;
    compiler-nix-name = "ghc984";
    index-state = indexState;
    shell = {
      withHoogle = false;
      tools = {
        cabal = { index-state = toolIndexState; };
        cabal-fmt = { index-state = toolIndexState; };
        fourmolu = { index-state = toolIndexState; };
        hlint = { index-state = toolIndexState; };
      };
      buildInputs = with pkgs; [
        just
        lean4
        purs
        spago-unstable
        purs-tidy-bin.purs-tidy-0_10_0
        esbuild
        nodejs_20
      ];
      shellHook = ''
        echo "packages: ${keri-hs}" > cabal.project.local
      '';
    };
    cabalProjectLocal = ''
      packages: ${keri-hs}
    '';
  }).shell;
in {
  packages = flake.packages;
  devShells.default = project.shell;
  devShells.ci = ciShell;
}
