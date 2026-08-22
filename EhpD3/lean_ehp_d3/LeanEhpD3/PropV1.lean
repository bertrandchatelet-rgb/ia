import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanEhpD3.V1
import LeanEhpD3.LemmaPsi
import LeanEhpD3.Constants

/-!
# Prop V1 — rational packaging (`proof_d3_en.md` Part V §1.2)

Constants and algebraic comparisons used once the Beta integrals are bounded.
-/

namespace LeanEhpD3.PropV1

open Real LeanEhpD3.V1 LeanEhpD3.LemmaPsi LeanEhpD3.Constants

/-- `m₀` lower/upper rational brackets used in the write-up (`≈ 3.64297`). -/
noncomputable def m0_lo : ℝ := 364 / 100
noncomputable def m0_hi : ℝ := 365 / 100

theorem m0_lo_lt_hi : m0_lo < m0_hi := by
  simp only [m0_lo, m0_hi]; norm_num

/-- `κ_N ≤ 447/1000` (paper: `≤ 0.4469`). -/
noncomputable def kappaN_hi : ℝ := 447 / 1000

theorem kappaN_hi_bound : (4469 : ℝ) / 10000 < kappaN_hi := by
  simp only [kappaN_hi]; norm_num

/-- Small-ε majorant coefficient `181/100`. -/
theorem E_coeff : (9 : ℝ) / 5 + 1 / 100 = 181 / 100 :=
  E_small_coeff

/-- On `(0, 1/5]`, `1.81 ε^{5/6} = (181/100) ε^{5/6}`. -/
theorem E_small_form {ε : ℝ} :
    (181 / 100) * ε ^ ((5 : ℝ) / 6) =
      ((9 : ℝ) / 5 + 1 / 100) * ε ^ ((5 : ℝ) / 6) := by
  rw [E_coeff]

/-- Pack Lemma ψ into the Prop V1 namespace. -/
theorem psi_bound {υ : ℝ} (hυ : 1 < υ) :
    psi υ ≤ (1 / 3) * (υ - 1) ^ (-((5 : ℝ) / 6)) :=
  lemma_psi hυ

/-- Domain bridge: V1 small ⇒ V1. -/
theorem small_to_V1 {ε : ℝ} (h : V1SmallDomain ε) : V1Domain ε :=
  V1SmallDomain.to_V1 h

/-- `2^{1/3} > 1` (used in `Δ_G = 2^{1/3} ε^{1/6} M`). -/
theorem two_cbrt_pos : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) :=
  two_cbrt_gt_one

end LeanEhpD3.PropV1
