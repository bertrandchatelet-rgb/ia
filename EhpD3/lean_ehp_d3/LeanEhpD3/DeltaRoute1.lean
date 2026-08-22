import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.BetaBound

/-!
# Route 1 threshold (`proof_d3_en.md` Part VI §6, Part VII §3)

Part VI closes `(★)` on `ε ∈ (0,1/5]` through

* **Theorem Δ (exact representation)** `Δ_G = 2^{1/3} ε^{1/6} M(ε)`, with
  `M(ε) = ∫₀^{1/ε} N(υ) (1-εν)^{-1/2} dυ`;
* **Theorem Δ′ (lower bound)** `M(ε) ≥ B(1/2,2/3) − 2 ε^{5/6}` on `(0,1/5]`;
* the resulting threshold `seuil₁(ε) = (3/2) Δ_G / κ^{1/3}`, with
  `κ^{1/3} = (ε(1-ε))^{1/6}`.

This file proves, **with no numeric hypothesis left**, that the Route-1 threshold
exceeds Theorem U's majorant `19/5` on the whole of `(0,1/5]`:

`seuil₁(ε) = (3/2)·2^{1/3}·M(ε)/(1-ε)^{1/6} ≥ (3/2)·2^{1/3}·(B − 2ε^{5/6}) > 19/5`.

The Beta constant is *not* a decimal from the paper: it is
`LeanEhpD3.BetaBound.Beta_ge`, proved from the integral itself.  The only input
left open here is Theorem Δ′ (the integral inequality `M(ε) ≥ B − 2ε^{5/6}`),
carried by the hypothesis `hM`.
-/

namespace LeanEhpD3.DeltaRoute1

open Real LeanEhpD3.BetaBound

/-! ## The two objects of Theorem Δ -/

/-- `κ^{1/3} = (ε(1-ε))^{1/6}` (Part IV, `κ² = ε(1-ε)`). -/
noncomputable def kappaCbrt (ε : ℝ) : ℝ := (ε * (1 - ε)) ^ ((1 : ℝ) / 6)

/-- `Δ_G = 2^{1/3} ε^{1/6} M(ε)` (Theorem Δ). -/
noncomputable def DeltaG (ε M : ℝ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) * ε ^ ((1 : ℝ) / 6) * M

/-- The threshold of `(★)`: `(3/2) Δ_G / κ^{1/3}`. -/
noncomputable def thr (ε M : ℝ) : ℝ := (3 / 2) * DeltaG ε M / kappaCbrt ε

/-- Cancellation of `ε^{1/6}`: the threshold does not depend on `ε` through
`Δ_G`'s prefactor. -/
theorem thr_eq {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    thr ε M = (3 / 2) * (2 : ℝ) ^ ((1 : ℝ) / 3) * M / (1 - ε) ^ ((1 : ℝ) / 6) := by
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  have hsplit : (ε * (1 - ε)) ^ ((1 : ℝ) / 6)
      = ε ^ ((1 : ℝ) / 6) * (1 - ε) ^ ((1 : ℝ) / 6) :=
    Real.mul_rpow hε0.le h1ε.le
  have he : (0 : ℝ) < ε ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hε0 _
  have hf : (0 : ℝ) < (1 - ε) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos h1ε _
  simp only [thr, DeltaG, kappaCbrt, hsplit]
  field_simp
  ring

/-! ## Numeric ingredients -/

/-- `2^{1/3} ≥ 1.259` (`1.259³ = 1.995… ≤ 2`). -/
theorem two_cbrt_ge : (1259 : ℝ) / 1000 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  have hR : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hcube : ((1259 : ℝ) / 1000) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
    rw [hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

/-- `(1/5)^{5/6} ≤ 0.262` (`0.262⁶ = 3.2345…·10⁻⁴ ≥ 5⁻⁵`). -/
theorem fifth_pow_le : ((1 : ℝ) / 5) ^ ((5 : ℝ) / 6) ≤ (262 : ℝ) / 1000 := by
  have hR : (((1 : ℝ) / 5) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) = ((1 : ℝ) / 5) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast (((1 : ℝ) / 5) ^ ((5 : ℝ) / 6)) 6,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1 / 5)]
    norm_num
  have hpow : (((1 : ℝ) / 5) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) ≤ ((262 : ℝ) / 1000) ^ (6 : ℕ) := by
    rw [hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow

/-- On `(0,1/5]`, `ε^{5/6} ≤ 0.262`. -/
theorem eps_pow_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    ε ^ ((5 : ℝ) / 6) ≤ (262 : ℝ) / 1000 :=
  le_trans (Real.rpow_le_rpow hε0.le hε (by norm_num)) fifth_pow_le

/-- `(1-ε)^{1/6} ≤ 1` for `ε ∈ [0,1)`. -/
theorem one_sub_rpow_le_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (1 - ε) ^ ((1 : ℝ) / 6) ≤ 1 :=
  Real.rpow_le_one (by linarith) (by linarith) (by norm_num)

/-! ## The Route-1 closure -/

/--
**Route-1 threshold (`ε ∈ (0,1/5]`).**

Given Theorem Δ′ in the form `B(1/2,2/3) − 2 ε^{5/6} ≤ M(ε)`, the threshold of the
master inequality is strictly above Theorem U's majorant `19/5`:

`19/5 < (3/2) Δ_G/κ^{1/3}`.

Everything numeric is proved: `B(1/2,2/3) ≥ 2.57` comes from
`BetaBound.Beta_ge`, `2^{1/3} ≥ 1.259` and `ε^{5/6} ≤ 0.262` from integer
comparisons.  Numerically the left side is `≥ 3.86` at `ε = 1/5` with coefficient 2.
-/
theorem thr_gt_nineteen_fifths {ε M : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5)
    (hM : Beta - 2 * ε ^ ((5 : ℝ) / 6) ≤ M) :
    (19 : ℝ) / 5 < thr ε M := by
  have hε1 : ε < 1 := by linarith
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  have hden : (0 : ℝ) < (1 - ε) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos h1ε _
  have hden1 : (1 - ε) ^ ((1 : ℝ) / 6) ≤ 1 := one_sub_rpow_le_one hε0.le hε1
  have hB : (257 : ℝ) / 100 ≤ Beta := Beta_ge
  have hep : ε ^ ((5 : ℝ) / 6) ≤ (262 : ℝ) / 1000 := eps_pow_le hε0 hε
  have hM' : (2046 : ℝ) / 1000 ≤ M := by nlinarith [hB, hep, hM]
  have h2 : (1259 : ℝ) / 1000 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := two_cbrt_ge
  -- numerator bound: (3/2)·2^{1/3}·M ≥ (3/2)·1.259·2.046 = 3.864… > 19/5
  have hnum : (19 : ℝ) / 5 < (3 / 2) * (2 : ℝ) ^ ((1 : ℝ) / 3) * M := by
    nlinarith [h2, hM']
  have hnum0 : (0 : ℝ) < (3 / 2) * (2 : ℝ) ^ ((1 : ℝ) / 3) * M := by linarith
  rw [thr_eq hε0 hε1, lt_div_iff₀ hden]
  calc (19 : ℝ) / 5 * (1 - ε) ^ ((1 : ℝ) / 6)
      ≤ (19 : ℝ) / 5 * 1 := by
        exact mul_le_mul_of_nonneg_left hden1 (by norm_num)
    _ = (19 : ℝ) / 5 := by ring
    _ < (3 / 2) * (2 : ℝ) ^ ((1 : ℝ) / 3) * M := hnum

/-- Packaged Route-1 input: what Part VII must supply for `ε ∈ (0,1/5]`. -/
structure Route1 where
  /-- `ε = (1-β₀)/2 ∈ (0,1/5]`. -/
  ε : ℝ
  /-- `M(ε)` of Theorem Δ. -/
  M : ℝ
  hε0 : 0 < ε
  hε : ε ≤ 1 / 5
  /-- **Theorem Δ′.** The only analytic input; the constant `B(1/2,2/3)` is the
  Lean-defined integral of `BetaBound`. -/
  theorem_Delta_prime : Beta - 2 * ε ^ ((5 : ℝ) / 6) ≤ M

/-- On Route 1 the gain threshold beats Theorem U's majorant. -/
theorem Route1.gap (r : Route1) : (19 : ℝ) / 5 < thr r.ε r.M :=
  thr_gt_nineteen_fifths r.hε0 r.hε r.theorem_Delta_prime

end LeanEhpD3.DeltaRoute1
