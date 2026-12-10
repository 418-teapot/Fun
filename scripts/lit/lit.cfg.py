import os

import lit.formats

_here = os.path.dirname(os.path.abspath(__file__))
_root = os.path.dirname(os.path.dirname(_here))
_bin = os.path.join(_root, ".lake", "build", "bin")

_filecheck = os.environ.get("FILECHECK", "FileCheck")
_not = os.environ.get("NOT", "not")

config.test_format = lit.formats.ShTest(execute_external=False)
config.suffixes = [".fun"]

config.test_exec_root = os.path.join(_root, ".lake", "lit", config.name)

config.substitutions.extend(
    [
        ("%fun", os.path.join(_bin, "fun")),
        ("%FileCheck", _filecheck),
        ("%not", _not),
    ]
)
