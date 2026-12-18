#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(cat lean-toolchain) == leanprover/lean4:v4.37.0 ]]
[[ $(lean --githash) == 8ace68f13a4e75a6379035dc8cb6366221ca8c1d ]]
python3 -I - <<'PYTHON'
import json
manifest = json.load(open("lake-manifest.json"))
if manifest["name"].strip("«»") != "lean-nano-llvm" or manifest["packages"] != []:
    raise SystemExit("unexpected Lake manifest")
PYTHON
