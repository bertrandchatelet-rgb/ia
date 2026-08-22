import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import LeanEhpD3.Quadratures
import LeanEhpD3.TheoremLambda

/-!
# Theorem W — zone `Ω ≤ 3` bound `U_A` (`proof_d3_en.md` Part VI §2.1)

`U_A := 2[√3 W₁ + ½ W₂ − 3·4^{-1/3} W₃]`.

Here `U_A` is **defined from the quadratures proved in `Quadratures.lean`**
(and no longer from a hard-coded decimal), and a rational majorant is derived
from proved bounds on `√3`, `√7`, `π`, `log 2`, `4^{-1/3}` and `W₃`.

The value obtained here is `U_A ≤ 2155/1000`, from the `k ≤ 4` octic minorant
`W₃ ≥ 13256/10000` of `Quadratures.W3_ge_k4`. Combined with the certified
`U_B(Λ) ≤ 16434/10000` under `Λ ≤ log(256/9)`, one has
`U_A + U_B < 19/5`.
-/

namespace LeanEhpD3.TheoremW

open Real LeanEhpD3.Quadratures Set
open Finset

/-! ## Numeric brackets -/

theorem sqrt_three_le : √3 ≤ 17321 / 10000 := by
  have h : (3 : ℝ) ≤ (17321 / 10000 : ℝ) ^ 2 := by norm_num
  calc √3 ≤ √((17321 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt h
    _ = 17321 / 10000 := Real.sqrt_sq (by norm_num)

theorem sqrt_seven_le : √7 ≤ 26458 / 10000 := by
  have h : (7 : ℝ) ≤ (26458 / 10000 : ℝ) ^ 2 := by norm_num
  calc √7 ≤ √((26458 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt h
    _ = 26458 / 10000 := Real.sqrt_sq (by norm_num)

theorem pi_div_three_le : π / 3 ≤ 104720 / 100000 := by
  have h := Real.pi_lt_d6
  norm_num at h
  linarith

/-- `(√3+√7)/2 ≤ 2.18895`. -/
theorem arg_le : (√3 + √7) / 2 ≤ 218895 / 100000 := by
  have h3 := sqrt_three_le
  have h7 := sqrt_seven_le
  linarith

theorem arg_ge_one : (1 : ℝ) ≤ (√3 + √7) / 2 := by
  have h3 : (1 : ℝ) ≤ √3 := by
    have h : √1 ≤ √3 := Real.sqrt_le_sqrt (by norm_num)
    simp only [Real.sqrt_one] at h; exact h
  have h7 : (1 : ℝ) ≤ √7 := by
    have h : √1 ≤ √7 := Real.sqrt_le_sqrt (by norm_num)
    simp only [Real.sqrt_one] at h; exact h
  linarith

theorem one_div_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    (1 : ℝ) / (1 + t) ≤ 1 - t + t ^ 2 := by
  have hpos : 0 < 1 + t := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [pow_nonneg ht 3]

/-- `log(1+x) ≤ x - x²/2 + x³/3` for `x ≥ 0`. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  rcases eq_or_lt_of_le hx with hx0 | hx
  · subst hx0; simp [Real.log_one]
  · let F : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
    have hF0 : F 0 = 0 := by simp [F, Real.log_one]
    have hcont : ContinuousOn F (Icc 0 x) := by
      unfold F
      apply ContinuousOn.sub
      · fun_prop
      · apply ContinuousOn.log
        · fun_prop
        · intro t ht
          linarith [ht.1]
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) x,
        HasDerivAt F (1 - t + t ^ 2 - 1 / (1 + t)) t := by
      intro t ht
      have h1 := hasDerivAt_id t
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (t ^ 2) t := by
        have := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
        convert this using 1; ring
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
        have inner : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        exact inner.log (by linarith [ht.1])
      simpa [sub_eq_add_neg, one_div] using ((h1.sub h2).add h3).sub hlog
    obtain ⟨ξ, hξ, hξeq⟩ :=
      exists_hasDerivAt_eq_slope F (fun t => 1 - t + t ^ 2 - 1 / (1 + t))
        hx hcont hderiv
    have hF' : 0 ≤ 1 - ξ + ξ ^ 2 - 1 / (1 + ξ) := by
      linarith [one_div_one_add_le_cubic (le_of_lt hξ.1)]
    have hxpos : (0 : ℝ) < x := hx
    have hFx : F x = (1 - ξ + ξ ^ 2 - 1 / (1 + ξ)) * x := by
      have h := hξeq
      rw [eq_div_iff (sub_ne_zero.2 hxpos.ne'), hF0, sub_zero, sub_zero] at h
      linarith
    have : 0 ≤ F x := by
      rw [hFx]
      exact mul_nonneg hF' (le_of_lt hxpos)
    simp [F] at this
    linarith

/-- `log((√3+√7)/2) ≤ 0.7835`. -/
theorem log_arg_le : Real.log ((√3 + √7) / 2) ≤ 7835 / 10000 := by
  have hmono : Real.log ((√3 + √7) / 2) ≤ Real.log (218895 / 100000 : ℝ) :=
    Real.log_le_log (by linarith [arg_ge_one]) arg_le
  have hsplit : (218895 / 100000 : ℝ) = 2 * (218895 / 200000) := by norm_num
  have hlogmul : Real.log (218895 / 100000 : ℝ)
      = Real.log 2 + Real.log (218895 / 200000 : ℝ) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  have hx : (218895 / 200000 : ℝ) = 1 + 18895 / 200000 := by norm_num
  have hsmall : Real.log (218895 / 200000 : ℝ)
      ≤ (18895 / 200000 : ℝ) - (18895 / 200000) ^ 2 / 2
        + (18895 / 200000) ^ 3 / 3 := by
    rw [hx]
    exact log_one_add_le_cubic (by norm_num)
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  norm_num at hlog2
  rw [hlogmul] at hmono
  linarith

theorem four_neg_third_ge : (6299 : ℝ) / 10000 ≤ (4 : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hbase : (0 : ℝ) < 4 := by norm_num
  have hcube : ((6299 : ℝ) / 10000) ^ (3 : ℕ) ≤ ((4 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) := by
    have hR : ((4 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) = (4 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul hbase.le]
      norm_num
    rw [hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

theorem four_neg_third_ge_tight :
    (62996 : ℝ) / 100000 ≤ (4 : ℝ) ^ (-(1 : ℝ) / 3) := by
  have hbase : (0 : ℝ) < 4 := by norm_num
  have hcube :
      ((62996 : ℝ) / 100000) ^ (3 : ℕ) ≤ ((4 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) := by
    have hR : ((4 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) = (4 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul hbase.le]
      norm_num
    rw [hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

theorem three_neg_third_lt :
    (3 : ℝ) ^ (-((1 : ℝ) / 3)) < (693362 : ℝ) / 1000000 := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hcube : ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 = (1 : ℝ) / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3]
    simp [Real.rpow_neg h3, Real.rpow_one]
  have hR : (1 : ℝ) / 3 < ((693362 : ℝ) / 1000000) ^ 3 := by norm_num
  have : ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 < ((693362 : ℝ) / 1000000) ^ 3 := by
    rwa [hcube]
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) this

/-! ## `U_A` from the quadratures -/

/-- `U_A = 2[√3 W₁ + ½ W₂ − 3·4^{-1/3} W₃]` (Theorem W of Part VI). -/
noncomputable def UA : ℝ :=
  2 * (√3 * W1 + (1 / 2) * W2 - 3 * (4 : ℝ) ^ (-(1 : ℝ) / 3) * W3)

theorem W1_nonneg : 0 ≤ W1 := by
  rw [W1_closed]
  have h1 : 0 ≤ Real.log ((√3 + √7) / 2) := Real.log_nonneg arg_ge_one
  have h2 : 0 ≤ π / 3 := by positivity
  linarith

theorem W1_le : W1 ≤ 18307 / 10000 := by
  rw [W1_closed]
  have := log_arg_le
  have := pi_div_three_le
  linarith

theorem W2_le : W2 ≤ 8229 / 10000 := by
  rw [W2_closed]
  have := sqrt_seven_le
  linarith

/-- Rational majorant of the zone-A contribution, from the `k ≤ 4` octic. -/
theorem UA_le : UA ≤ 2155 / 1000 := by
  have hhead : √3 * W1 ≤ (17321 / 10000) * (18307 / 10000) :=
    mul_le_mul sqrt_three_le W1_le W1_nonneg (by norm_num)
  have hW2 : (1 / 2 : ℝ) * W2 ≤ (1 / 2) * (8229 / 10000) := by
    linarith [W2_le]
  have hW3 : (13256 : ℝ) / 10000 ≤ W3 := W3_ge_k4
  have htail : (3 : ℝ) * (62996 / 100000) * (13256 / 10000)
      ≤ 3 * (4 : ℝ) ^ (-(1 : ℝ) / 3) * W3 := by
    have h1 : (3 : ℝ) * (62996 / 100000) ≤ 3 * (4 : ℝ) ^ (-(1 : ℝ) / 3) := by
      linarith [four_neg_third_ge_tight]
    exact mul_le_mul h1 hW3 (by norm_num) (by positivity)
  simp only [UA]
  nlinarith [hhead, hW2, htail]

theorem UA_le_coarse : UA ≤ 23 / 10 :=
  le_trans UA_le (by norm_num)

/-! ## `U_B` (zone `Ω ≥ 3`), conditionally on the logarithmic quadrature

`U_B = ((3 + 7·3^{-1/3})/16) · Λ_log` with `Λ_log ≤ log(256/9)` (Lemma S,
already proved algebraically in `TheoremLambda.S_product_le_sixteen`).

The identity `Λ_log = log(16 S₊²S₋²/9)` is an improper integral not yet
formalized, so `Λ_log` is kept here as an **explicit hypothesis**: everything
downstream of it is Lean-proved. -/

/-- `log(3/2) ≥ 744857/1837080`, truncation of `-log(1-1/3)` (positive terms). -/
theorem log_three_halves_ge :
    (744857 : ℝ) / 1837080 ≤ Real.log (3 / 2) := by
  have hx : |(1 : ℝ) / 3| < 1 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    norm_num
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hlog : -Real.log (1 - 1 / 3) = Real.log (3 / 2) := by
    have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [h23, ← Real.log_inv]
    field_simp
  have hpartial :
      (∑ n ∈ range 8, ((1 : ℝ) / 3) ^ (n + 1) / (n + 1)) = (744857 : ℝ) / 1837080 := by
    simp [sum_range_succ]
    norm_num
  have hle :=
    sum_le_hasSum (range 8)
      (fun _ _ => by positivity) hsum
  rw [hlog] at hle
  linarith [hpartial]

/-- `log 3 ≥ 1.0986`. -/
theorem log_three_ge : (10986 : ℝ) / 10000 ≤ Real.log 3 := by
  have hsplit : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 : (6931471803 : ℝ) / 10000000000 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    exact this
  have h32 := log_three_halves_ge
  rw [hsplit]
  linarith

/-- `log(256/9) ≤ 3.348`. -/
theorem log_256_div_9_le : Real.log ((256 : ℝ) / 9) ≤ 3348 / 1000 := by
  have h256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hdiv : Real.log ((256 : ℝ) / 9) = Real.log 256 - Real.log 9 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  norm_num at hlog2
  have hlog3 := log_three_ge
  rw [hdiv, h256, h9]
  linarith

/-- `U_B` as a function of the logarithmic quadrature `Λ`. -/
noncomputable def UBof (Λ : ℝ) : ℝ := ((3 + 7 * (3 : ℝ) ^ (-((1 : ℝ) / 3))) / 16) * Λ

theorem Lambda2_coeff_tight :
    (3 + 7 * (3 : ℝ) ^ (-((1 : ℝ) / 3))) / 16
      < (3 + 7 * (693362 / 1000000 : ℝ)) / 16 := by
  have h := three_neg_third_lt
  have hpos : (0 : ℝ) < 16 := by norm_num
  exact div_lt_div_of_pos_right (by nlinarith [h]) hpos

/-- Certified: if `0 ≤ Λ ≤ log(256/9)` then `U_B(Λ) ≤ 1.6434`. -/
theorem UBof_le {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Real.log ((256 : ℝ) / 9)) :
    UBof Λ ≤ 16434 / 10000 := by
  have hcoeff := Lambda2_coeff_tight
  have hcoeff0 : 0 < (3 + 7 * (3 : ℝ) ^ (-((1 : ℝ) / 3))) / 16 := by positivity
  have hΛle : Λ ≤ 3348 / 1000 := le_trans hΛ log_256_div_9_le
  have hnum : (3 + 7 * (693362 / 1000000 : ℝ)) / 16 = 3926767 / 8000000 := by
    norm_num
  simp only [UBof]
  nlinarith [hcoeff, hcoeff0, hΛ0, hΛle]

/-- **Certified uniform bound.** `U_A + U_B < 19/5`, conditionally on
`0 ≤ Λ_log ≤ log(256/9)`. -/
theorem UA_add_UBof_le {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Real.log ((256 : ℝ) / 9)) :
    UA + UBof Λ ≤ 3799 / 1000 := by
  have h1 := UA_le
  have h2 := UBof_le hΛ0 hΛ
  linarith

theorem UA_add_UBof_lt_U {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ Real.log ((256 : ℝ) / 9)) :
    UA + UBof Λ < 19 / 5 :=
  lt_of_le_of_lt (UA_add_UBof_le hΛ0 hΛ) (by norm_num)

/-- **Theorem U under the single remaining input of Part VI §3.**

The two numeric hypotheses `0 ≤ Λ` and `Λ ≤ log(256/9)` are no longer assumed:
they are *derived* from Lemma S (`TheoremLambda.Lambda_bracket_of_closed_form`)
once the logarithmic quadrature is given its closed form
`Λ_log = log(16 S₊²S₋²/9)`, `S₊²S₋² = ((1+√(1+u))(1+√(1-u)))²`.

So the whole zone-B branch now rests on **one** unformalized analytic identity
(the improper integral of Part VI §3), and nothing else. -/
theorem UA_add_UBof_lt_U_of_closed_form {u Λ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (3 : ℝ) / 4)
    (hΛ : Λ = Real.log (16 * ((1 + √(1 + u)) * (1 + √(1 - u))) ^ 2 / 9)) :
    UA + UBof Λ < 19 / 5 := by
  obtain ⟨h0, hle⟩ :=
    LeanEhpD3.TheoremLambda.Lambda_bracket_of_closed_form hu0 hu1 hΛ
  exact UA_add_UBof_lt_U h0 hle

end LeanEhpD3.TheoremW
