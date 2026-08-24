#!/usr/bin/env bash
# Verify Lean EHP d=3 certificate: library build + no sorry + conjecture module.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="${HOME}/.elan/bin:${PATH}"
cd "$ROOT"

echo "== lake build LeanEhpD3 =="
lake build LeanEhpD3

echo "== scan for sorry / admit in project sources =="
# Avoid false positives on compounds like "sorry-free" (`\bsorry\b` matches there).
SORRY_RE='(^|[^[:alnum:]_-])(sorry|admit)([^[:alnum:]_-]|$)'
if command -v rg >/dev/null 2>&1; then
  if rg -n --glob '!.lake/**' --glob '*.lean' -e "$SORRY_RE" . ; then
    echo "FAIL: sorry/admit found" >&2
    exit 1
  fi
else
  if grep -RIn --exclude-dir=.lake -E "$SORRY_RE" --include='*.lean' . ; then
    echo "FAIL: sorry/admit found" >&2
    exit 1
  fi
fi
echo "OK: no sorry/admit"

echo "== conjecture interface present =="
test -f LeanEhpD3/Conjecture.lean
grep -q 'ehp_d3_of_reduction_and_star' LeanEhpD3/Conjecture.lean
grep -q 'leanValidatedFragments' LeanEhpD3/Conjecture.lean
test -f .lake/build/lib/LeanEhpD3/Conjecture.olean
echo "OK: Conjecture.lean built"

echo "== optional lite exe checklist =="
# Native link of `lean_ehp_d3` is not part of the proof certificate; on some hosts
# `ld.lld` crashes (bus error) while `lake build LeanEhpD3` is already green.
if lake build lean_ehp_d3 >/dev/null 2>&1; then
  lake exe lean_ehp_d3
  echo "OK: lite exe ran"
else
  echo "SKIP: lean_ehp_d3 native link failed (toolchain/linker); library check above is sufficient"
fi

echo "OK: EHP d=3 Lean checklist passed (PARTIAL certificate — see Conjecture.lean)."
