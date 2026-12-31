#!/usr/bin/env bash
# Build the Lean 4 development of lem:onedescent and print the axiom audit.
# Needs elan (https://github.com/leanprover/elan); the toolchain is pinned in lean-toolchain.
set -euo pipefail
cd "$(dirname "$0")"
echo "toolchain: $(cat lean-toolchain)"
lean --version
lake build
lake env lean Check.lean
lake env leanchecker --fresh CutoffDescent
echo "leanchecker --fresh: OK"
echo "LEAN CHECK DONE"
