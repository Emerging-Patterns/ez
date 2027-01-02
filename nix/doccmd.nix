# doccmd, which runs a command on every code block of a document, from its
# wheel on PyPI. What it needs that nixpkgs lacks, or has in a version too old
# for it, is a wheel too. All of them are plain Python, so one file serves
# every system. The rest comes from the caller's nixpkgs, and the build fails,
# naming the package, when that is too old or too new for the wheels.
{ lib, python3Packages, fetchurl }:

let
  wheel = { pname, version, url, sha256, dependencies }:
    python3Packages.buildPythonPackage {
      inherit pname version dependencies;
      format = "wheel";
      src = fetchurl { inherit url sha256; };
      doCheck = false;
      meta.license = lib.licenses.mit;
    };

  beartype = wheel {
    pname = "beartype";
    version = "0.23.1";
    url = "https://files.pythonhosted.org/packages/1c/cb/2f6aa982e2860c1156830db3da7f823b71784ed7d533ca289ea9b6c6347a/beartype-0.23.1-py3-none-any.whl";
    sha256 = "4461b4dc57e3fdd6c8a8464b22cf118002eea107c33e9fef651c69068ab3cce3";
    dependencies = [ ];
  };

  markdown-it-py = wheel {
    pname = "markdown-it-py";
    version = "4.4.0";
    url = "https://files.pythonhosted.org/packages/18/9e/fe8e0e95757f448e97099819bdfcd0efeea28b85abb4944c13fa9165fe16/markdown_it_py-4.4.0-py3-none-any.whl";
    sha256 = "54aabf22be5c222fb6267aa11bed4c616658c7cee1ba0dc9bd87a1e3258395ad";
    dependencies = [ python3Packages.mdurl ];
  };

  mdit-py-plugins = wheel {
    pname = "mdit-py-plugins";
    version = "0.8.0";
    url = "https://files.pythonhosted.org/packages/14/48/4e237c2bdf843b527a6f5ef23681974335ff92653b5729290d9d44539916/mdit_py_plugins-0.8.0-py3-none-any.whl";
    sha256 = "f8a0ef23a46fd7f647512f9df77b66aefeabd9909ac0fa384ccfa5619c06f31d";
    dependencies = [ markdown-it-py ];
  };

  myst-parser = wheel {
    pname = "myst-parser";
    version = "5.2.1";
    url = "https://files.pythonhosted.org/packages/fa/5c/cea001df25d444919aa4eadc5c4a81fe2f921af73ae91639e5e254f3f2a3/myst_parser-5.2.1-py3-none-any.whl";
    sha256 = "7fa3531303efc8f8818d0f9fddc3dc0b674979ecade48d7de4ff11e8390ea077";
    dependencies = with python3Packages; [
      docutils jinja2 markdown-it-py mdit-py-plugins pyyaml sphinx
    ];
  };

  unopt = wheel {
    pname = "unopt";
    version = "0.3.0";
    url = "https://files.pythonhosted.org/packages/a4/6c/c4ff11374270a91c8e20d162a25ee483b9ff37c34a5ac8b50392bd0235f6/unopt-0.3.0-py3-none-any.whl";
    sha256 = "b1fa0fd51c4fdf504add9685b25bd617e0b054f3cc12763edce488a70c4cc7ff";
    dependencies = [ ];
  };

  click-compose = wheel {
    pname = "click-compose";
    version = "2026.12.12";
    url = "https://files.pythonhosted.org/packages/6c/69/84c5c3598a706367789cc0ac48c5f4f4a1d92426e0e3d0246fdc6f1b9f3a/click_compose-2026.12.12-py3-none-any.whl";
    sha256 = "372f6ab15d7ad672be1028229873862f7e4ac5b6763686864fdb41b7d5f7f82c";
    dependencies = with python3Packages; [ beartype click ];
  };

  sybil-extras = wheel {
    pname = "sybil-extras";
    version = "2026.12.14";
    url = "https://files.pythonhosted.org/packages/1d/25/cfe0fa57128ec867d5200b2d0a5a35613433ab861a544a4f803e7799316a/sybil_extras-2026.12.14-py3-none-any.whl";
    sha256 = "1968805d28f3d664bf4436bbeb8b1479972b77efe10facf6204c6af48c9b0648";
    dependencies = with python3Packages; [ beartype markdown-it-py myst-parser sybil unopt ];
  };
in
python3Packages.toPythonApplication (wheel {
  pname = "doccmd";
  version = "2026.12.14";
  url = "https://files.pythonhosted.org/packages/d2/aa/b91a109714c613f11a053a7b6bcef2dfd54341e8716a94068011afe2bac4/doccmd-2026.12.14-py3-none-any.whl";
  sha256 = "13875321776b8fb257a1d58cfa76191949b642244fe411e4fdad2445b60052f1";
  dependencies = with python3Packages; [
    beartype charset-normalizer click click-compose cloup dulwich pygments sybil sybil-extras
  ];
})
