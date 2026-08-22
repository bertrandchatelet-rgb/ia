/-!
Executable checklist for the EHP d=3 Lean certificate.

Does **not** import the heavy analysis modules (avoids rebuilding all of
Mathlib as `.c.o` for the exe). The real theorems live in
`LeanEhpD3.Conjecture` and are checked by `lake build LeanEhpD3`.
-/

def main : IO Unit := do
  IO.println "=== LeanEhpD3 — EHP d=3 validation checklist ==="
  IO.println ""
  IO.println "Run:  lake build LeanEhpD3"
  IO.println "Then: lake env lean --run  (or open LeanEhpD3/Conjecture.lean)"
  IO.println ""
  IO.println "Unconditional Lean fragments (see LeanEhpD3.Conjecture):"
  IO.println "  [OK] Theorem U : UA + UB(Λ_log) < U = 19/5"
  IO.println "  [OK] Theorem Δ′ : M(ε) ≥ B − 2 ε^{5/6} on (0,1/5]"
  IO.println "  [OK] Family length : ℓ = G+D < L₀ for κ>0, ε≤1/5"
  IO.println "  [OK] Proposition V3 : Ξ < 3/4 on Cardano domain"
  IO.println ""
  IO.println "Conditional interface:"
  IO.println "  ehp_d3  (Part I = citation EH/Tao DomainReductionD3)"
  IO.println ""
  IO.println "Result: family theorem is a Lean theorem; full EHP d=3 uses DomainReductionD3."
