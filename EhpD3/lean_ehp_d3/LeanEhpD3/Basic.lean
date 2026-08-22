-- Analytic scaffolding for EHP d=3 (critical-on-E family).
-- The conjecture interface lives in `LeanEhpD3.Conjecture`.

import LeanEhpD3.Conjecture
import LeanEhpD3.TheoremZ
import LeanEhpD3.LambdaQuad

namespace LeanEhpD3

open LeanEhpD3.Conjecture LeanEhpD3.TheoremZ LeanEhpD3.LambdaQuad

/-- Re-export: Theorem U, certified from the quadratures `W₁, W₂, W₃` and Lemma S
on the actual `S±`. -/
theorem theorem_U_certified (p : RealNorm) :
    LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof (LambdaLog p)
      < LeanEhpD3.TheoremU.U :=
  U_certified p

/-- Re-export: master schema `(★)`. -/
theorem master_star_closes {I Δ : ℝ}
    (hI : I ≤ LeanEhpD3.TheoremU.U)
    (hΔ : LeanEhpD3.TheoremU.U < Δ) : I < Δ :=
  LeanEhpD3.Master.star_comparison hI hΔ

/--
Full statement for a monic cubic, conditional only on the cited domain
reduction (Part I).  After Cardano normalisation, `ℓ ≤ L₀`.
-/
theorem ehp_d3_conditional
    (dr : DomainReductionD3) (p : MonicCubic) :
    LeanEhpD3.Geometric.ellCubic p ≤ LeanEhpD3.Geometric.L0 :=
  (ehp_d3 dr p).1

end LeanEhpD3
