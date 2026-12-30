{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    ez = {
      url = "github:Emerging-Patterns/ez";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { self, nixpkgs, ez }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      eachSystem = f: nixpkgs.lib.genAttrs systems (system: f system);
    in {
      packages = eachSystem (system: {
        default = ez.lib.${system}.mkPackage {
          bend = ez.packages.${system}.bend;
          src = self;
        };
      });

      checks = eachSystem (system: {
        proofs = ez.lib.${system}.mkProofs {
          ez = ez.packages.${system}.default;
          src = self;
        };
      });

      devShells = eachSystem (system: {
        default = ez.lib.${system}.mkShell {
          src = self;
          packages = [
            ez.packages.${system}.default
            ez.packages.${system}.bend
            ez.lib.${system}.bend-cc
          ];
        };
      });
    };
}
