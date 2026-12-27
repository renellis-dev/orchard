#!/usr/bin/env bash
# Run in a Lean 4.19.0 environment with built mathlib v4.19.0 in LEAN_PATH.
set -euo pipefail
: "$LEAN_PATH"
# "lake env" can supply paths relative to the caller, so keep its cwd.
source_dir="$(cd -- "$(dirname -- "$0")" && pwd -P)"
dest="$(mktemp -d)"
export LEAN_PATH="$dest:$LEAN_PATH"
lean --version
for mod in Cube Arithmetic Halving Recovery Peeling Gap Packing Collision Rhombus Stars Action TwoError LocalGroup StarTensor Rate RatInput Blocks Round Height Projections Chain Cycle Sharing Residues Tilt Colors LongCut LogBits Book FaceSum FaceAxis FaceSite FacePath FaceOrder FaceScale Check; do
    printf 'Checking %s\n' "$mod"
    lean --root="$source_dir" -o "$dest/$mod.olean" "$source_dir/$mod.lean"
done
echo 'Kernel checks completed.'
