#!/usr/bin/env bash
# Rebuild the theorem and run its type/axiom audit.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

version="$(lean --version)"
printf '%s\n' "$version"
if [[ "$version" != *'version 4.34.1,'* || "$version" != *'5045d0056413266e57c625dcd7c365b10e377c52'* ]]; then
  printf '%s\n' 'Use the official Lean 4.34.1 toolchain pinned in lean-toolchain.' >&2
  exit 1
fi

# Loads the committed manifest and materializes missing pinned package checkouts.
# Unlike lake update, this does not refresh the manifest.
lake --no-ansi env true
python3 scripts/check_pins.py
if [[ "${MELISSEN_MATHLIB_CACHE:-1}" != 0 ]]; then
  upstream=.lake/packages/malfatti/lean
  mapfile -t imports < <(
    git -C "$upstream" grep -hE '^(public )?import (all )?Mathlib\.' -- \
      Definitions Modules Results Definitions.lean Modules.lean Results.lean \
      | awk '{print $NF}' | sort -u
  )
  if [[ "${#imports[@]}" -lt 40 ]]; then
    printf '%s\n' 'The pinned upstream Mathlib import inventory could not be read.' >&2
    exit 1
  fi
  lake --no-ansi exe cache get "${imports[@]}" \
    Mathlib.Analysis.Normed.Module.Connected \
    Mathlib.Geometry.Euclidean.Angle.Incenter
fi
lake --no-ansi build @malfatti/+Results.Four +MelissenFour +Audit
