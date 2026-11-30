#!/usr/bin/env bash
# Download prebuilt outputs of Mathlib, cslib-frontier and Tau Ceti, so that `lake build` doesn't
# compile them. CSLib has no published cache; the parts of it that are needed compile in a few
# minutes. A cache miss is not an error: `lake build` then compiles what is missing.
set -eu
cd "$(dirname "$0")/.."
lake exe cache get
# The caches of cslib-frontier and Tau Ceti, declared in lakefile.toml, hold their whole libraries,
# of which only a part is needed. So only their mappings are downloaded here, and `lake build`
# downloads the outputs it needs.
lake cache get --service=complexitylib --repo=cslib-community/complexitylib \
    --package=cslib-frontier --mappings-only ||
  echo "note: no cached cslib-frontier outputs; lake build will compile them" >&2
lake cache get --service=tauceti --repo=TauCetiProject/TauCeti --package=TauCeti \
    --mappings-only ||
  echo "note: no cached Tau Ceti outputs; lake build will compile them" >&2
