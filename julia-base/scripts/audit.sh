#!/usr/bin/env bash
# Build the Lean project, reject forbidden proof escapes, and audit the C runtime
# and Base registries.
# Run from the package root. Writes .lake/audit.out.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

python3 scripts/check-hoist.py

# The Lean side of repro/*-differential*.jl.
harnesses=(
    abstractarray.interface_validation dict.Validation float.Check intfuncs.CheckPrevPow math.CheckBasic
    range.floating_check special.Float32Check special.exp.Check special.log.Check special.pow.Check special.rem2pi.Check special.trig.Check
)
LEAN_NUM_THREADS=2 lake build JuliaLean JuliaLean.Registry.Audit JuliaLean.Evidence \
    "${harnesses[@]/#/JuliaLean.Proofs.base.}"

python3 scripts/check-proof-escapes.py

lake env lean CRuntimeAudit.lean
lake env lean Audit.lean | tee .lake/audit.out
