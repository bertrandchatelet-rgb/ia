import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import LeanEhpD3.TheoremU
import LeanEhpD3.TheoremZ
import LeanEhpD3.WeightMono
import LeanEhpD3.V1
import LeanEhpD3.TheoremW
import LeanEhpD3.Quadratures

/-!
# Master inequality `(★)` — interface

`proof_d3_en.md` Part IV Proposition 3 / Part VI closing.
-/

namespace LeanEhpD3.Master

open Real LeanEhpD3.TheoremU LeanEhpD3.V1

/-- Placeholder majorant for `ℐ/κ`. -/
structure IBound where
  val : ℝ
  hU : val ≤ U

/-- Placeholder minorant for `Δ_G / κ`. -/
structure DeltaBound where
  val : ℝ
  hpos : 0 < val

/-- Schema of `(★)`: `I ≤ U < Δ ⇒ I < Δ`. -/
theorem star_comparison {I Δ : ℝ} (hI : I ≤ U) (hΔ : U < Δ) :
    I < Δ :=
  lt_of_le_of_lt hI hΔ

theorem E_small_pack {ε M : ℝ} (hε : 0 ≤ ε)
    (h : M ≤ ((9 : ℝ) / 5 + 1 / 100) * ε ^ ((5 : ℝ) / 6)) :
    M ≤ (181 / 100) * ε ^ ((5 : ℝ) / 6) :=
  E_le_of_nine_fifths hε h

theorem Phi_pos_A {z : ℝ} (hz0 : 0 < z) (hz : z ≤ (3 : ℝ) / 4) :
    0 < LeanEhpD3.TheoremZ.Phi z :=
  LeanEhpD3.TheoremZ.Phi_pos_of_le_three_quarters hz0 hz

theorem weight_criterion {β z : ℝ}
    (h : LeanEhpD3.WeightMono.WeightDomain β z) :
    let rr := LeanEhpD3.WeightMono.r β z
    let ρ := rr ^ ((3 : ℝ) / 2)
    (β * z) / 2 ≤ (1 - ρ) / (1 + ρ) :=
  LeanEhpD3.WeightMono.mono_criterion h

theorem I_over_kappa_lt_U : UA + UB < U :=
  UA_add_UB_lt_U

/-! ## Certified quadratures (Part VI Theorem W)

Unlike `TheoremU.UA` / `TheoremU.UB`, which are the *decimal constants copied
from the paper*, the following statements are derived inside Lean from the
integrals themselves. -/

/-- `W₁ = log((√3+√7)/2) + π/3` (exact, by the fundamental theorem of calculus). -/
theorem W1_closed_form :
    LeanEhpD3.Quadratures.W1 = Real.log ((√3 + √7) / 2) + Real.pi / 3 :=
  LeanEhpD3.Quadratures.W1_closed

/-- `W₂ = (√7−1)/2` (exact, by the fundamental theorem of calculus). -/
theorem W2_closed_form : LeanEhpD3.Quadratures.W2 = (√7 - 1) / 2 :=
  LeanEhpD3.Quadratures.W2_closed

/-- `W₃ ≥ 13256/10000` (proved lower bound, `k ≤ 4` truncation of `ŵ₁`). -/
theorem W3_lower_bound : (13256 : ℝ) / 10000 ≤ LeanEhpD3.Quadratures.W3 :=
  LeanEhpD3.Quadratures.W3_ge_k4

/-- **Certified** zone-A bound: `U_A ≤ 2155/1000`, computed from `W₁, W₂, W₃`.

This is the `k ≤ 4` octic truncation (paper: `U_A ≤ 2.1536`). -/
theorem UA_certified : LeanEhpD3.TheoremW.UA ≤ 2155 / 1000 :=
  LeanEhpD3.TheoremW.UA_le

/-- **Certified uniform majorant of `ℐ/κ`**, conditional on
`0 ≤ Λ_log ≤ log(256/9)`. Now strictly below `U = 19/5`. -/
theorem U_certified_of_Lambda {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : Λ ≤ Real.log ((256 : ℝ) / 9)) :
    LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof Λ < 19 / 5 :=
  LeanEhpD3.TheoremW.UA_add_UBof_lt_U hΛ0 hΛ

end LeanEhpD3.Master
