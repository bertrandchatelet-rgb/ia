import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import LeanEhpD3.WeightMono

/-!
# Quadratures `W₂, W₃` (`proof_d3_en.md` Part VI §2.1, Theorem W)

The weight envelope of Lemma W is the value of `ŵ` at `β₀ = 1` (i.e. `ε → 0`):

`ŵ₁(z) = ½[(1+z)^{-1/2} + (1-z)^{-1/2}]`.

Theorem W needs three quadratures on `[0, 3/4]`:

* `W₁ = ∫₀^{3/4} z^{-1/2} ŵ₁`,
* `W₂ = ∫₀^{3/4} ŵ₁`   (closed form `(√7-1)/2`),
* `W₃ = ∫₀^{3/4} z^{-1/3} ŵ₁`  (a *lower* bound is needed, since it enters
  with a minus sign).

This file proves:

* the **exact closed form** `W₂ = (√7-1)/2` (fundamental theorem of calculus);
* the pointwise minorant `ŵ₁(z) ≥ 1 + (3/8) z²` on `[0, 3/4]` — the `k ≤ 1`
  truncation of the positive-term series of Theorem W, proved here *without*
  any series expansion;
* the **`k ≤ 4` octic** minorant used by the paper, obtained from a cleared
  polynomial identity of degree 18 (no series, no `native_decide`);
* the resulting **proved lower bound** `W₃ ≥ 13256/10000`, hence `W₃ ≥ 13/10`.
-/

namespace LeanEhpD3.Quadratures

open Real MeasureTheory Set intervalIntegral

/-! ## The weight envelope `ŵ₁` in `√`-form -/

/-- `ŵ₁(z) = 1/(2√(1+z)) + 1/(2√(1-z))`, the `β₀ = 1` weight of Lemma W. -/
noncomputable def wOne (z : ℝ) : ℝ := 1 / (2 * √(1 + z)) + 1 / (2 * √(1 - z))

/-- Bridge with the `rpow` spelling used in `WeightMono`. -/
theorem wOne_eq_wHatOne {z : ℝ} (h0 : -1 < z) (h1 : z < 1) :
    wOne z = LeanEhpD3.WeightMono.wHatOne z := by
  have hp : (0 : ℝ) < 1 + z := by linarith
  have hm : (0 : ℝ) < 1 - z := by linarith
  have e1 : (1 + z) ^ (-((1 : ℝ) / 2)) = (√(1 + z))⁻¹ := by
    rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  have e2 : (1 - z) ^ (-((1 : ℝ) / 2)) = (√(1 - z))⁻¹ := by
    rw [Real.rpow_neg hm.le, ← Real.sqrt_eq_rpow]
  simp only [wOne, LeanEhpD3.WeightMono.wHatOne, e1, e2]
  ring

theorem wOne_pos {z : ℝ} (h0 : -1 < z) (h1 : z < 1) : 0 < wOne z := by
  have hp : (0 : ℝ) < 1 + z := by linarith
  have hm : (0 : ℝ) < 1 - z := by linarith
  have hsp : 0 < √(1 + z) := Real.sqrt_pos.mpr hp
  have hsm : 0 < √(1 - z) := Real.sqrt_pos.mpr hm
  have t1 : 0 < 1 / (2 * √(1 + z)) := by positivity
  have t2 : 0 < 1 / (2 * √(1 - z)) := by positivity
  simpa [wOne] using add_pos t1 t2

theorem continuousOn_wOne : ContinuousOn wOne (uIcc (0 : ℝ) (3 / 4)) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hplus : ContinuousOn (fun z : ℝ => 1 / (2 * √(1 + z))) (Icc (0 : ℝ) (3 / 4)) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.mul
        (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
    · intro x hx
      have hx0 : (0 : ℝ) ≤ x := hx.1
      have hs : (0 : ℝ) < √(1 + x) := Real.sqrt_pos.mpr (by linarith)
      positivity
  have hminus : ContinuousOn (fun z : ℝ => 1 / (2 * √(1 - z))) (Icc (0 : ℝ) (3 / 4)) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_const.mul
        (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
    · intro x hx
      have hx1 : x ≤ (3 : ℝ) / 4 := hx.2
      have hs : (0 : ℝ) < √(1 - x) := Real.sqrt_pos.mpr (by linarith)
      positivity
  exact hplus.add hminus

theorem intervalIntegrable_wOne :
    IntervalIntegrable wOne volume 0 (3 / 4) :=
  continuousOn_wOne.intervalIntegrable

theorem continuousOn_invSqrtPlus :
    ContinuousOn (fun z : ℝ => 1 / √(1 + z)) (uIcc (0 : ℝ) (3 / 4)) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  apply ContinuousOn.div continuousOn_const
    (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := hx.1
  exact ne_of_gt (Real.sqrt_pos.mpr (by linarith))

theorem continuousOn_invSqrtMinus :
    ContinuousOn (fun z : ℝ => 1 / √(1 - z)) (uIcc (0 : ℝ) (3 / 4)) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  apply ContinuousOn.div continuousOn_const
    (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
  intro x hx
  have hx1 : x ≤ (3 : ℝ) / 4 := hx.2
  exact ne_of_gt (Real.sqrt_pos.mpr (by linarith))

/-- On `(0,∞)` the `rpow` and `√` spellings of `z^{-1/2}` agree. -/
theorem rpow_neg_half {z : ℝ} (hz : 0 < z) : z ^ (-(1 : ℝ) / 2) = 1 / √z := by
  rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hz.le,
    ← Real.sqrt_eq_rpow, one_div]

/-! ## `W₂` : exact closed form -/

/-- Antiderivative of `ŵ₁`. -/
noncomputable def W2anti (z : ℝ) : ℝ := √(1 + z) - √(1 - z)

theorem hasDerivAt_W2anti {z : ℝ} (h0 : -1 < z) (h1 : z < 1) :
    HasDerivAt W2anti (wOne z) z := by
  have hp : (0 : ℝ) < 1 + z := by linarith
  have hm : (0 : ℝ) < 1 - z := by linarith
  have inner1 : HasDerivAt (fun t : ℝ => 1 + t) 1 z := by
    simpa using (hasDerivAt_id z).const_add (1 : ℝ)
  have inner2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
  have d1 : HasDerivAt (fun t : ℝ => √(1 + t)) (1 / (2 * √(1 + z))) z :=
    inner1.sqrt (ne_of_gt hp)
  have d2 : HasDerivAt (fun t : ℝ => √(1 - t)) (-1 / (2 * √(1 - z))) z :=
    inner2.sqrt (ne_of_gt hm)
  have hsub := d1.sub d2
  have hval : 1 / (2 * √(1 + z)) - -1 / (2 * √(1 - z)) = wOne z := by
    simp only [wOne]; ring
  rw [hval] at hsub
  exact hsub

theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem W2anti_three_quarters : W2anti (3 / 4) = (√7 - 1) / 2 := by
  simp only [W2anti]
  have h1 : (1 : ℝ) + 3 / 4 = 7 / 4 := by norm_num
  have h2 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
  rw [h1, h2]
  have e1 : √((7 : ℝ) / 4) = √7 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7), sqrt_four]
  have e2 : √((1 : ℝ) / 4) = 1 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), sqrt_four, Real.sqrt_one]
  rw [e1, e2]; ring

theorem W2anti_zero : W2anti 0 = 0 := by
  simp [W2anti]

/-- `W₂ := ∫₀^{3/4} ŵ₁`. -/
noncomputable def W2 : ℝ := ∫ z in (0 : ℝ)..(3 / 4), wOne z

/-- **Theorem W (closed form of `W₂`).** `∫₀^{3/4} ŵ₁ = (√7 - 1)/2`. -/
theorem W2_closed : W2 = (√7 - 1) / 2 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (3 / 4), HasDerivAt W2anti (wOne x) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)] at hx
    exact hasDerivAt_W2anti (by linarith [hx.1]) (by linarith [hx.2])
  have hFTC : W2 = W2anti (3 / 4) - W2anti 0 :=
    integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_wOne
  rw [hFTC, W2anti_three_quarters, W2anti_zero, sub_zero]

/-! ## `W₁` : exact closed form (two improper integrals) -/

/-- `z ↦ z^{-1/2}(1+z)^{-1/2}`. -/
noncomputable def w1plus (z : ℝ) : ℝ := z ^ (-(1 : ℝ) / 2) * (1 / √(1 + z))

/-- `z ↦ z^{-1/2}(1-z)^{-1/2}`. -/
noncomputable def w1minus (z : ℝ) : ℝ := z ^ (-(1 : ℝ) / 2) * (1 / √(1 - z))

theorem intervalIntegrable_w1plus :
    IntervalIntegrable w1plus volume 0 (3 / 4) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).mul_continuousOn continuousOn_invSqrtPlus

theorem intervalIntegrable_w1minus :
    IntervalIntegrable w1minus volume 0 (3 / 4) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).mul_continuousOn continuousOn_invSqrtMinus

/-- Antiderivative for the `+` branch: `2 log(√z + √(1+z))`. -/
noncomputable def G1 (z : ℝ) : ℝ := 2 * Real.log (√z + √(1 + z))

/-- Antiderivative for the `−` branch: `2 arcsin √z`. -/
noncomputable def H1 (z : ℝ) : ℝ := 2 * Real.arcsin (√z)

theorem hasDerivAt_G1 {z : ℝ} (hz : 0 < z) : HasDerivAt G1 (w1plus z) z := by
  have hp : (0 : ℝ) < 1 + z := by linarith
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  have hsp : 0 < √(1 + z) := Real.sqrt_pos.mpr hp
  have d1 : HasDerivAt (fun t : ℝ => √t) (1 / (2 * √z)) z :=
    Real.hasDerivAt_sqrt (ne_of_gt hz)
  have inner : HasDerivAt (fun t : ℝ => 1 + t) 1 z := by
    simpa using (hasDerivAt_id z).const_add (1 : ℝ)
  have d2 : HasDerivAt (fun t : ℝ => √(1 + t)) (1 / (2 * √(1 + z))) z :=
    inner.sqrt (ne_of_gt hp)
  have dsum := d1.add d2
  have hne : √z + √(1 + z) ≠ 0 := by positivity
  have dlog := dsum.log hne
  have dfin := dlog.const_mul (2 : ℝ)
  have hval : 2 * ((1 / (2 * √z) + 1 / (2 * √(1 + z))) / (√z + √(1 + z))) = w1plus z := by
    simp only [w1plus, rpow_neg_half hz]
    field_simp
    ring
  rw [hval] at dfin
  exact dfin

theorem hasDerivAt_H1 {z : ℝ} (hz : 0 < z) (hz1 : z < 1) : HasDerivAt H1 (w1minus z) z := by
  have hm : (0 : ℝ) < 1 - z := by linarith
  have hsz : 0 < √z := Real.sqrt_pos.mpr hz
  have hsq : √z ^ 2 = z := Real.sq_sqrt hz.le
  have hne1 : √z ≠ 1 := by
    intro h
    rw [h] at hsq; norm_num at hsq; linarith
  have hnem : √z ≠ -1 := by
    intro h; rw [h] at hsz; norm_num at hsz
  have darcsin : HasDerivAt Real.arcsin (1 / √(1 - √z ^ 2)) (√z) :=
    Real.hasDerivAt_arcsin hnem hne1
  have d1 : HasDerivAt (fun t : ℝ => √t) (1 / (2 * √z)) z :=
    Real.hasDerivAt_sqrt (ne_of_gt hz)
  have dcomp := darcsin.comp z d1
  have dfin := dcomp.const_mul (2 : ℝ)
  have hval : 2 * (1 / √(1 - √z ^ 2) * (1 / (2 * √z))) = w1minus z := by
    rw [hsq]
    simp only [w1minus, rpow_neg_half hz]
    have hsm : (0 : ℝ) < √(1 - z) := Real.sqrt_pos.mpr hm
    field_simp
    ring
  rw [hval] at dfin
  exact dfin

theorem G1_zero : G1 0 = 0 := by
  simp [G1]

theorem G1_three_quarters : G1 (3 / 4) = 2 * Real.log ((√3 + √7) / 2) := by
  simp only [G1]
  have h1 : (1 : ℝ) + 3 / 4 = 7 / 4 := by norm_num
  rw [h1]
  have e1 : √((3 : ℝ) / 4) = √3 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), sqrt_four]
  have e2 : √((7 : ℝ) / 4) = √7 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 7), sqrt_four]
  have e3 : √3 / 2 + √7 / 2 = (√3 + √7) / 2 := by ring
  rw [e1, e2, e3]

theorem H1_zero : H1 0 = 0 := by
  simp [H1]

theorem arcsin_sqrt_three_div_two : Real.arcsin (√3 / 2) = π / 3 := by
  have hsin : Real.sin (π / 3) = √3 / 2 := Real.sin_pi_div_three
  rw [← hsin, Real.arcsin_sin] <;> nlinarith [Real.pi_pos]

theorem H1_three_quarters : H1 (3 / 4) = 2 * π / 3 := by
  simp only [H1]
  have e1 : √((3 : ℝ) / 4) = √3 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), sqrt_four]
  rw [e1, arcsin_sqrt_three_div_two]
  ring

/-- `∫₀^{3/4} dz/(√z √(1+z)) = 2 log((√3+√7)/2)`. -/
theorem W1plus_closed :
    (∫ z in (0 : ℝ)..(3 / 4), w1plus z) = 2 * Real.log ((√3 + √7) / 2) := by
  have hcont : ContinuousOn G1 (Icc (0 : ℝ) (3 / 4)) := by
    have hlog : ContinuousOn (fun z : ℝ => Real.log (√z + √(1 + z))) (Icc (0 : ℝ) (3 / 4)) := by
      apply ContinuousOn.log
      · exact (Real.continuous_sqrt.comp_continuousOn (by fun_prop)).add
          (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
      · intro x hx
        have hx0 : (0 : ℝ) ≤ x := hx.1
        have : (0 : ℝ) < √(1 + x) := Real.sqrt_pos.mpr (by linarith)
        have h2 : (0 : ℝ) ≤ √x := Real.sqrt_nonneg _
        positivity
    exact continuousOn_const.mul hlog
  have hres := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (by norm_num : (0 : ℝ) ≤ 3 / 4) hcont
    (fun x hx => (hasDerivAt_G1 hx.1).hasDerivWithinAt)
    intervalIntegrable_w1plus
  rw [hres, G1_three_quarters, G1_zero, sub_zero]

/-- `∫₀^{3/4} dz/(√z √(1-z)) = 2π/3`. -/
theorem W1minus_closed :
    (∫ z in (0 : ℝ)..(3 / 4), w1minus z) = 2 * π / 3 := by
  have hcont : ContinuousOn H1 (Icc (0 : ℝ) (3 / 4)) := by
    have : ContinuousOn (fun z : ℝ => Real.arcsin (√z)) (Icc (0 : ℝ) (3 / 4)) :=
      Real.continuous_arcsin.comp_continuousOn
        (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
    exact continuousOn_const.mul this
  have hres := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (by norm_num : (0 : ℝ) ≤ 3 / 4) hcont
    (fun x hx => (hasDerivAt_H1 hx.1 (by linarith [hx.2])).hasDerivWithinAt)
    intervalIntegrable_w1minus
  rw [hres, H1_three_quarters, H1_zero, sub_zero]

/-- `W₁ := ∫₀^{3/4} z^{-1/2} ŵ₁`. -/
noncomputable def W1 : ℝ := ∫ z in (0 : ℝ)..(3 / 4), z ^ (-(1 : ℝ) / 2) * wOne z

theorem w1_split (z : ℝ) :
    z ^ (-(1 : ℝ) / 2) * wOne z = (1 / 2) * w1plus z + (1 / 2) * w1minus z := by
  simp only [wOne, w1plus, w1minus]; ring

/-- **Theorem W (closed form of `W₁`).** `W₁ = log((√3+√7)/2) + π/3`. -/
theorem W1_closed : W1 = Real.log ((√3 + √7) / 2) + π / 3 := by
  have hcongr : W1 = ∫ z in (0 : ℝ)..(3 / 4), ((1 / 2) * w1plus z + (1 / 2) * w1minus z) := by
    simp only [W1, w1_split]
  rw [hcongr, intervalIntegral.integral_add
      (intervalIntegrable_w1plus.const_mul _) (intervalIntegrable_w1minus.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    W1plus_closed, W1minus_closed]
  ring

/-! ## `W₃` : pointwise minorant and integral lower bound -/

/-- `√(1-t) ≥ 1 - t/2 - t²/2` on `[0,1]` (cleared form: `t²(3+t)(1-t) ≥ 0`). -/
theorem sqrt_one_sub_lb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t / 2 - t ^ 2 / 2 ≤ √(1 - t) := by
  have h1 : (0 : ℝ) ≤ 1 - t := by linarith
  have hs0 : 0 ≤ √(1 - t) := Real.sqrt_nonneg _
  have hs2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1
  have hpoly : (1 - t / 2 - t ^ 2 / 2) ^ 2 ≤ 1 - t := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 3 + t)) h1]
  rcases le_or_lt (1 - t / 2 - t ^ 2 / 2) 0 with h | h
  · linarith
  · nlinarith [hs2, hs0, hpoly, h]

/-- `ŵ₁(z) ≥ 1 + (3/8) z²` on `[0, 3/4]`.

This is the `k ≤ 1` truncation of `ŵ₁(z) = Σₖ C(4k,2k) z^{2k}/16^k`, proved
algebraically: with `a = √(1+z)`, `b = √(1-z)` one has `ŵ₁ = (a+b)/(2ab)`,
`(a+b)² = 2 + 2ab` and `(ab)² = 1 - z²`, so the claim reduces after squaring to
`2 + 2√(1-z²) ≥ 4(1-z²)(1 + 3z²/8)²`, closed by `sqrt_one_sub_lb`. -/
theorem wOne_ge_quad {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 4) :
    1 + (3 / 8) * z ^ 2 ≤ wOne z := by
  have hp : (0 : ℝ) < 1 + z := by linarith
  have hm : (0 : ℝ) < 1 - z := by linarith
  set a := √(1 + z) with ha
  set b := √(1 - z) with hb
  have ha0 : 0 < a := Real.sqrt_pos.mpr hp
  have hb0 : 0 < b := Real.sqrt_pos.mpr hm
  have ha2 : a ^ 2 = 1 + z := Real.sq_sqrt hp.le
  have hb2 : b ^ 2 = 1 - z := Real.sq_sqrt hm.le
  have hab0 : 0 < a * b := mul_pos ha0 hb0
  have hab2 : (a * b) ^ 2 = 1 - z ^ 2 := by rw [mul_pow, ha2, hb2]; ring
  -- `ab = √(1 - z²)`
  have habeq : a * b = √(1 - z ^ 2) := by
    rw [ha, hb, ← Real.sqrt_mul hp.le]
    congr 1; ring
  -- lower bound for `√(1 - z²)`
  have hz2 : (0 : ℝ) ≤ z ^ 2 := sq_nonneg z
  have hz2' : z ^ 2 ≤ 1 := by nlinarith
  have hlb : 1 - z ^ 2 / 2 - (z ^ 2) ^ 2 / 2 ≤ a * b := by
    rw [habeq]; exact sqrt_one_sub_lb hz2 hz2'
  -- `ŵ₁ = (a+b)/(2ab)`
  have hw : wOne z = (a + b) / (2 * (a * b)) := by
    simp only [wOne, ← ha, ← hb]
    field_simp
    ring
  rw [hw, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (a * b))]
  -- both sides nonnegative, compare squares
  have hL : 0 ≤ (1 + 3 / 8 * z ^ 2) * (2 * (a * b)) := by positivity
  have hR : 0 ≤ a + b := by positivity
  have hsum : (a + b) ^ 2 = 2 + 2 * (a * b) := by nlinarith [ha2, hb2]
  have hsq : ((1 + 3 / 8 * z ^ 2) * (2 * (a * b))) ^ 2 ≤ (a + b) ^ 2 := by
    have hexp : ((1 + 3 / 8 * z ^ 2) * (2 * (a * b))) ^ 2
        = 4 * (1 - z ^ 2) * (1 + 3 / 8 * z ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, hab2]; ring
    rw [hexp, hsum]
    nlinarith [hlb, hz2, hz2', pow_nonneg hz0 4, pow_nonneg hz0 6]
  exact (sq_le_sq₀ hL hR).1 hsq

/-! ### `k ≤ 4` octic minorant

The paper truncates `ŵ₁(z) = Σₖ C(4k,2k) z^{2k}/16^k` at `k ≤ 4`. Clearing the
same `√`-identity as `wOne_ge_quad` produces a degree-18 polynomial which factors
as `-t⁵ Q(t) / 2⁵⁸` with `Q` increasing on `[0,∞)` and `Q(9/16) < 0`. -/

/-- Even polynomial in `t = z²` for the `k ≤ 4` truncation. -/
noncomputable def qPoly (t : ℝ) : ℝ :=
  (1 : ℝ) + (3 / 8) * t + (35 / 128) * t ^ 2 + (231 / 1024) * t ^ 3
    + (12870 / 65536) * t ^ 4

/-- Remainder factor of `(1-t) - (2(1-t) qPoly² - 1)²`. -/
noncomputable def QPoly (t : ℝ) : ℝ :=
  (-406282740602765312 : ℝ)
    + (85411712513081344 : ℝ) * t
    + (38599523924180992 : ℝ) * t ^ 2
    + (25493595502936064 : ℝ) * t ^ 3
    + (19006547229147136 : ℝ) * t ^ 4
    + (194020622781644800 : ℝ) * t ^ 5
    + (107150456823742464 : ℝ) * t ^ 6
    + (78408803809492992 : ℝ) * t ^ 7
    + (62026959277375488 : ℝ) * t ^ 8
    + (51115459525549056 : ℝ) * t ^ 9
    + (18032132041672320 : ℝ) * t ^ 10
    + (9083090687267025 : ℝ) * t ^ 11
    + (4449488723286750 : ℝ) * t ^ 12
    + (1714723915100625 : ℝ) * t ^ 13

/-- Pointwise octic minorant of `ŵ₁`. -/
noncomputable def wOneOctic (z : ℝ) : ℝ :=
  1 + (3 / 8) * z ^ 2 + (35 / 128) * z ^ 4 + (231 / 1024) * z ^ 6
    + (12870 / 65536) * z ^ 8

theorem wOneOctic_eq_qPoly (z : ℝ) : wOneOctic z = qPoly (z ^ 2) := by
  simp only [wOneOctic, qPoly]; ring

theorem octic_remainder_identity (t : ℝ) :
    (1 - t) - ((2 : ℝ) * (1 - t) * qPoly t ^ 2 - 1) ^ 2
      = -(t ^ 5) * QPoly t / (288230376151711744 : ℝ) := by
  simp only [qPoly, QPoly]
  ring

theorem QPoly_at_nine_sixteenths : QPoly ((9 : ℝ) / 16) < 0 := by
  simp only [QPoly]
  norm_num

theorem QPoly_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 9 / 16) :
    QPoly t ≤ QPoly (9 / 16) := by
  simp only [QPoly]
  gcongr

theorem qPoly_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ qPoly t := by
  simp only [qPoly]
  positivity

/-- `2(1-t)q(t)² - 1 ≤ √(1-t)` on `[0, 9/16]`. -/
theorem needed_le_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 9 / 16) :
    (2 : ℝ) * (1 - t) * qPoly t ^ 2 - 1 ≤ √(1 - t) := by
  set needed := (2 : ℝ) * (1 - t) * qPoly t ^ 2 - 1
  have h1t : 0 ≤ 1 - t := by nlinarith
  have hs0 : 0 ≤ √(1 - t) := Real.sqrt_nonneg _
  have hs2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t
  have hQ : QPoly t < 0 :=
    lt_of_le_of_lt (QPoly_le ht0 ht) QPoly_at_nine_sixteenths
  have hid := octic_remainder_identity t
  have hrem : 0 ≤ -(t ^ 5) * QPoly t / (288230376151711744 : ℝ) := by
    have hpow : 0 ≤ t ^ 5 := pow_nonneg ht0 5
    have hneg : 0 ≤ -QPoly t := neg_nonneg.mpr (le_of_lt hQ)
    have : -(t ^ 5) * QPoly t = t ^ 5 * (-QPoly t) := by ring
    rw [this]
    exact div_nonneg (mul_nonneg hpow hneg) (by norm_num)
  have hsq : needed ^ 2 ≤ 1 - t := by
    have : needed = (2 : ℝ) * (1 - t) * qPoly t ^ 2 - 1 := rfl
    rw [this]
    linarith [hid, hrem]
  rcases le_or_lt needed 0 with h | h
  · exact le_trans h hs0
  · exact (sq_le_sq₀ (le_of_lt h) hs0).1 (by nlinarith [hs2, hsq])

set_option maxHeartbeats 400000 in
/-- `ŵ₁(z) ≥ 1 + (3/8)z² + (35/128)z⁴ + (231/1024)z⁶ + (12870/65536)z⁸` on `[0, 3/4]`. -/
theorem wOne_ge_octic {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 4) :
    wOneOctic z ≤ wOne z := by
  have hp : (0 : ℝ) < 1 + z := by linarith
  have hm : (0 : ℝ) < 1 - z := by linarith
  set a := √(1 + z)
  set b := √(1 - z)
  have ha0 : 0 < a := Real.sqrt_pos.mpr hp
  have hb0 : 0 < b := Real.sqrt_pos.mpr hm
  have ha2 : a ^ 2 = 1 + z := Real.sq_sqrt hp.le
  have hb2 : b ^ 2 = 1 - z := Real.sq_sqrt hm.le
  have habeq : a * b = √(1 - z ^ 2) := by
    rw [← Real.sqrt_mul hp.le]; congr 1; ring
  have hz2 : (0 : ℝ) ≤ z ^ 2 := sq_nonneg z
  have hz2' : z ^ 2 ≤ (9 : ℝ) / 16 := by nlinarith [hz0, hz1]
  have hw : wOne z = (a + b) / (2 * (a * b)) := by
    simp only [wOne]
    field_simp
    ring
  rw [hw, wOneOctic_eq_qPoly, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (a * b))]
  set t := z ^ 2
  set q := qPoly t
  have ht0 : 0 ≤ t := hz2
  have ht : t ≤ 9 / 16 := hz2'
  have hneeded : (2 : ℝ) * (1 - t) * q ^ 2 - 1 ≤ a * b := by
    rw [habeq]
    simpa [t] using needed_le_sqrt ht0 ht
  have hL : 0 ≤ q * (2 * (a * b)) :=
    mul_nonneg (qPoly_nonneg ht0) (by positivity)
  have hR : 0 ≤ a + b := by positivity
  have h1t : 0 ≤ 1 - t := by nlinarith
  have hab2 : (a * b) ^ 2 = 1 - t := by
    rw [habeq, Real.sq_sqrt h1t]
  have hsum : (a + b) ^ 2 = 2 + 2 * (a * b) := by nlinarith [ha2, hb2]
  have hexp : (q * (2 * (a * b))) ^ 2 = 4 * (1 - t) * q ^ 2 := by
    rw [mul_pow, mul_pow, hab2]; ring
  have h2 : 2 + 2 * (a * b) ≥ 2 + 2 * ((2 : ℝ) * (1 - t) * q ^ 2 - 1) := by
    nlinarith [hneeded]
  have h3 : 2 + 2 * ((2 : ℝ) * (1 - t) * q ^ 2 - 1) = 4 * (1 - t) * q ^ 2 := by
    ring
  have hsq : (q * (2 * (a * b))) ^ 2 ≤ (a + b) ^ 2 := by
    rw [hexp, hsum]; nlinarith [h2, h3]
  exact (sq_le_sq₀ hL hR).1 hsq

theorem wOne_ge_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 4) : 1 ≤ wOne z := by
  have := wOne_ge_quad hz0 hz1
  nlinarith [sq_nonneg z]

/-- Integrand of `W₃`. -/
noncomputable def w3fun (z : ℝ) : ℝ := z ^ (-(1 : ℝ) / 3) * wOne z

/-- Its proved minorant `z^{-1/3} + (3/8) z^{5/3}`. -/
noncomputable def w3min (z : ℝ) : ℝ := z ^ (-(1 : ℝ) / 3) + (3 / 8) * z ^ ((5 : ℝ) / 3)

/-- `W₃ := ∫₀^{3/4} z^{-1/3} ŵ₁`. -/
noncomputable def W3 : ℝ := ∫ z in (0 : ℝ)..(3 / 4), w3fun z

theorem intervalIntegrable_w3fun :
    IntervalIntegrable w3fun volume 0 (3 / 4) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)).mul_continuousOn continuousOn_wOne

theorem intervalIntegrable_w3min :
    IntervalIntegrable w3min volume 0 (3 / 4) := by
  apply IntervalIntegrable.add
  · exact intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (5 : ℝ) / 3)).const_mul _

theorem w3min_le_w3fun {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 4) :
    w3min z ≤ w3fun z := by
  rcases eq_or_lt_of_le hz0 with hz | hz
  · -- `z = 0`: both sides vanish (`0 ^ r = 0` for `r ≠ 0`)
    simp only [w3min, w3fun, ← hz]
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    norm_num
  · have hzne : z ≠ 0 := ne_of_gt hz
    have hpow : z ^ (-(1 : ℝ) / 3) * z ^ 2 = z ^ ((5 : ℝ) / 3) := by
      have h2 : (z : ℝ) ^ (2 : ℕ) = z ^ ((2 : ℝ)) := by
        rw [← Real.rpow_natCast z 2]; norm_num
      rw [h2, ← Real.rpow_add hz]
      norm_num
    have hpos : 0 < z ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hz _
    have hmono := wOne_ge_quad hz0 hz1
    have := mul_le_mul_of_nonneg_left hmono (le_of_lt hpos)
    simp only [w3min, w3fun]
    calc
      z ^ (-(1 : ℝ) / 3) + 3 / 8 * z ^ ((5 : ℝ) / 3)
          = z ^ (-(1 : ℝ) / 3) * (1 + 3 / 8 * z ^ 2) := by rw [← hpow]; ring
      _ ≤ z ^ (-(1 : ℝ) / 3) * wOne z := this

/-- Exact value of the minorant integral. -/
theorem integral_w3min :
    (∫ z in (0 : ℝ)..(3 / 4), w3min z)
      = (3 / 2) * ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3)
        + (9 / 64) * ((3 : ℝ) / 4) ^ ((8 : ℝ) / 3) := by
  have h1 : (∫ z in (0 : ℝ)..(3 / 4), z ^ (-(1 : ℝ) / 3))
      = ((3 : ℝ) / 4) ^ (-(1 : ℝ) / 3 + 1) / (-(1 : ℝ) / 3 + 1) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))]
    rw [Real.zero_rpow (by norm_num : -(1 : ℝ) / 3 + 1 ≠ 0)]
    ring
  have h2 : (∫ z in (0 : ℝ)..(3 / 4), z ^ ((5 : ℝ) / 3))
      = ((3 : ℝ) / 4) ^ ((5 : ℝ) / 3 + 1) / ((5 : ℝ) / 3 + 1) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < (5 : ℝ) / 3))]
    rw [Real.zero_rpow (by norm_num : (5 : ℝ) / 3 + 1 ≠ 0)]
    ring
  have hsplit : (∫ z in (0 : ℝ)..(3 / 4), w3min z)
      = (∫ z in (0 : ℝ)..(3 / 4), z ^ (-(1 : ℝ) / 3))
        + (3 / 8) * ∫ z in (0 : ℝ)..(3 / 4), z ^ ((5 : ℝ) / 3) := by
    simp only [w3min]
    rw [intervalIntegral.integral_add
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < (5 : ℝ) / 3)).const_mul _)]
    rw [intervalIntegral.integral_const_mul]
  rw [hsplit, h1, h2]
  norm_num
  ring

/-- **Proved lower bound for `W₃` from the quadratic truncation.** -/
theorem W3_lower :
    (3 / 2) * ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3)
      + (9 / 64) * ((3 : ℝ) / 4) ^ ((8 : ℝ) / 3) ≤ W3 := by
  rw [← integral_w3min]
  refine intervalIntegral.integral_mono_on (by norm_num)
    intervalIntegrable_w3min intervalIntegrable_w3fun ?_
  intro x hx
  exact w3min_le_w3fun hx.1 hx.2

/-! ### Octic integrand and `W₃ ≥ 1.3256` -/

/-- Integrand minorant `z^{-1/3} ·` (k≤4 octic). -/
noncomputable def w3octic (z : ℝ) : ℝ := z ^ (-(1 : ℝ) / 3) * wOneOctic z

theorem continuousOn_wOneOctic : ContinuousOn wOneOctic (uIcc (0 : ℝ) (3 / 4)) := by
  unfold wOneOctic
  fun_prop

theorem intervalIntegrable_w3octic :
    IntervalIntegrable w3octic volume 0 (3 / 4) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)).mul_continuousOn continuousOn_wOneOctic

theorem w3octic_le_w3fun {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 4) :
    w3octic z ≤ w3fun z := by
  rcases eq_or_lt_of_le hz0 with hz | hz
  · simp only [w3octic, w3fun, ← hz]
    rw [Real.zero_rpow (by norm_num)]
    norm_num
  · have hpos : 0 < z ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hz _
    have := mul_le_mul_of_nonneg_left (wOne_ge_octic hz0 hz1) (le_of_lt hpos)
    simpa [w3octic, w3fun] using this

theorem w3octic_expand {z : ℝ} (hz : 0 ≤ z) :
    w3octic z
      = z ^ (-(1 : ℝ) / 3)
        + (3 / 8) * z ^ ((5 : ℝ) / 3)
        + (35 / 128) * z ^ ((11 : ℝ) / 3)
        + (231 / 1024) * z ^ ((17 : ℝ) / 3)
        + (12870 / 65536) * z ^ ((23 : ℝ) / 3) := by
  simp only [w3octic, wOneOctic]
  rcases eq_or_lt_of_le hz with hz0 | hz
  · subst hz0
    simp [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 3 ≠ 0)),
      Real.zero_rpow (by norm_num : ((5 : ℝ) / 3 ≠ 0)),
      Real.zero_rpow (by norm_num : ((11 : ℝ) / 3 ≠ 0)),
      Real.zero_rpow (by norm_num : ((17 : ℝ) / 3 ≠ 0)),
      Real.zero_rpow (by norm_num : ((23 : ℝ) / 3 ≠ 0))]
  · have h2 : z ^ (2 : ℕ) = z ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have h4 : z ^ (4 : ℕ) = z ^ (4 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have h6 : z ^ (6 : ℕ) = z ^ (6 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have h8 : z ^ (8 : ℕ) = z ^ (8 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    rw [h2, h4, h6, h8]
    have e2 : z ^ (-(1 : ℝ) / 3) * z ^ (2 : ℝ) = z ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_add hz]; norm_num
    have e4 : z ^ (-(1 : ℝ) / 3) * z ^ (4 : ℝ) = z ^ ((11 : ℝ) / 3) := by
      rw [← Real.rpow_add hz]; norm_num
    have e6 : z ^ (-(1 : ℝ) / 3) * z ^ (6 : ℝ) = z ^ ((17 : ℝ) / 3) := by
      rw [← Real.rpow_add hz]; norm_num
    have e8 : z ^ (-(1 : ℝ) / 3) * z ^ (8 : ℝ) = z ^ ((23 : ℝ) / 3) := by
      rw [← Real.rpow_add hz]; norm_num
    calc
      z ^ (-(1 : ℝ) / 3)
          * (1 + 3 / 8 * z ^ (2 : ℝ) + 35 / 128 * z ^ (4 : ℝ)
            + 231 / 1024 * z ^ (6 : ℝ) + 12870 / 65536 * z ^ (8 : ℝ))
        = z ^ (-(1 : ℝ) / 3)
          + (3 / 8) * (z ^ (-(1 : ℝ) / 3) * z ^ (2 : ℝ))
          + (35 / 128) * (z ^ (-(1 : ℝ) / 3) * z ^ (4 : ℝ))
          + (231 / 1024) * (z ^ (-(1 : ℝ) / 3) * z ^ (6 : ℝ))
          + (12870 / 65536) * (z ^ (-(1 : ℝ) / 3) * z ^ (8 : ℝ)) := by ring
      _ = z ^ (-(1 : ℝ) / 3)
          + (3 / 8) * z ^ ((5 : ℝ) / 3)
          + (35 / 128) * z ^ ((11 : ℝ) / 3)
          + (231 / 1024) * z ^ ((17 : ℝ) / 3)
          + (12870 / 65536) * z ^ ((23 : ℝ) / 3) := by
        rw [e2, e4, e6, e8]

theorem integral_rpow_three_quarters {p : ℝ} (hp : -1 < p) :
    (∫ z in (0 : ℝ)..(3 / 4), z ^ p) = ((3 : ℝ) / 4) ^ (p + 1) / (p + 1) := by
  rw [integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  ring

private theorem integrable_rpow_p {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun z : ℝ => z ^ p) volume 0 (3 / 4) :=
  intervalIntegral.intervalIntegrable_rpow' hp

/-- Closed form of the octic minorant integral, factored by `(3/4)^{2/3}`. -/
theorem integral_w3octic :
    (∫ z in (0 : ℝ)..(3 / 4), w3octic z)
      = ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3)
        * (34487124897 / 21474836480 : ℝ) := by
  have hp0 : (-1 : ℝ) < -(1 : ℝ) / 3 := by norm_num
  have hp1 : (-1 : ℝ) < (5 : ℝ) / 3 := by norm_num
  have hp2 : (-1 : ℝ) < (11 : ℝ) / 3 := by norm_num
  have hp3 : (-1 : ℝ) < (17 : ℝ) / 3 := by norm_num
  have hp4 : (-1 : ℝ) < (23 : ℝ) / 3 := by norm_num
  have hcongr :
      (∫ z in (0 : ℝ)..(3 / 4), w3octic z)
        = ∫ z in (0 : ℝ)..(3 / 4),
          z ^ (-(1 : ℝ) / 3)
            + (3 / 8) * z ^ ((5 : ℝ) / 3)
            + (35 / 128) * z ^ ((11 : ℝ) / 3)
            + (231 / 1024) * z ^ ((17 : ℝ) / 3)
            + (12870 / 65536) * z ^ ((23 : ℝ) / 3) := by
    refine intervalIntegral.integral_congr ?_
    intro z hz
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)] at hz
    exact w3octic_expand hz.1
  have I0 := integrable_rpow_p hp0
  have I1 := (integrable_rpow_p hp1).const_mul (3 / 8 : ℝ)
  have I2 := (integrable_rpow_p hp2).const_mul (35 / 128 : ℝ)
  have I3 := (integrable_rpow_p hp3).const_mul (231 / 1024 : ℝ)
  have I4 := (integrable_rpow_p hp4).const_mul (12870 / 65536 : ℝ)
  rw [hcongr]
  -- left-associated sum matching `+` in the integrand
  rw [intervalIntegral.integral_add (((I0.add I1).add I2).add I3) I4]
  rw [intervalIntegral.integral_add ((I0.add I1).add I2) I3]
  rw [intervalIntegral.integral_add (I0.add I1) I2]
  rw [intervalIntegral.integral_add I0 I1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [integral_rpow_three_quarters hp0, integral_rpow_three_quarters hp1,
    integral_rpow_three_quarters hp2, integral_rpow_three_quarters hp3,
    integral_rpow_three_quarters hp4]
  -- reduce exponents: p+1 = 2/3, 8/3, 14/3, 20/3, 26/3
  have hpos : (0 : ℝ) < 3 / 4 := by norm_num
  have e0 : -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 := by norm_num
  have e1 : (5 : ℝ) / 3 + 1 = (8 : ℝ) / 3 := by norm_num
  have e2 : (11 : ℝ) / 3 + 1 = (14 : ℝ) / 3 := by norm_num
  have e3 : (17 : ℝ) / 3 + 1 = (20 : ℝ) / 3 := by norm_num
  have e4 : (23 : ℝ) / 3 + 1 = (26 : ℝ) / 3 := by norm_num
  rw [e0, e1, e2, e3, e4]
  have d0 : (2 : ℝ) / 3 ≠ 0 := by norm_num
  have d1 : (8 : ℝ) / 3 ≠ 0 := by norm_num
  have d2 : (14 : ℝ) / 3 ≠ 0 := by norm_num
  have d3 : (20 : ℝ) / 3 ≠ 0 := by norm_num
  have d4 : (26 : ℝ) / 3 ≠ 0 := by norm_num
  -- (3/4)^{2/3+2k} = (3/4)^{2/3} (3/4)^{2k}
  have f1 : ((3 : ℝ) / 4) ^ ((8 : ℝ) / 3)
      = ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3) * ((3 : ℝ) / 4) ^ (2 : ℕ) := by
    rw [show (8 : ℝ) / 3 = (2 : ℝ) / 3 + 2 by norm_num,
      Real.rpow_add hpos, ← Real.rpow_natCast]
    norm_num
  have f2 : ((3 : ℝ) / 4) ^ ((14 : ℝ) / 3)
      = ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3) * ((3 : ℝ) / 4) ^ (4 : ℕ) := by
    rw [show (14 : ℝ) / 3 = (2 : ℝ) / 3 + 4 by norm_num,
      Real.rpow_add hpos, ← Real.rpow_natCast]
    norm_num
  have f3 : ((3 : ℝ) / 4) ^ ((20 : ℝ) / 3)
      = ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3) * ((3 : ℝ) / 4) ^ (6 : ℕ) := by
    rw [show (20 : ℝ) / 3 = (2 : ℝ) / 3 + 6 by norm_num,
      Real.rpow_add hpos, ← Real.rpow_natCast]
    norm_num
  have f4 : ((3 : ℝ) / 4) ^ ((26 : ℝ) / 3)
      = ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3) * ((3 : ℝ) / 4) ^ (8 : ℕ) := by
    rw [show (26 : ℝ) / 3 = (2 : ℝ) / 3 + 8 by norm_num,
      Real.rpow_add hpos, ← Real.rpow_natCast]
    norm_num
  rw [f1, f2, f3, f4]
  norm_num
  ring

theorem W3_octic_le :
    ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3) * (34487124897 / 21474836480 : ℝ) ≤ W3 := by
  rw [← integral_w3octic]
  refine intervalIntegral.integral_mono_on (by norm_num)
    intervalIntegrable_w3octic intervalIntegrable_w3fun ?_
  intro x hx
  exact w3octic_le_w3fun hx.1 hx.2

theorem three_quarters_two_thirds_ge_tight :
    (82548 : ℝ) / 100000 ≤ ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3) := by
  have hbase : (0 : ℝ) < 3 / 4 := by norm_num
  have hcube :
      ((82548 : ℝ) / 100000) ^ (3 : ℕ)
        ≤ (((3 : ℝ) / 4) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
    have : (((3 : ℝ) / 4) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = ((3 : ℝ) / 4) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (((3 : ℝ) / 4) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hbase.le]
      norm_num
    rw [this]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

/-- Paper-strength rational minorant: `W₃ ≥ 1.3256`. -/
theorem W3_ge_k4 : (13256 : ℝ) / 10000 ≤ W3 := by
  have hc := three_quarters_two_thirds_ge_tight
  have hI := W3_octic_le
  have hmul :
      (82548 : ℝ) / 100000 * (34487124897 / 21474836480)
        ≤ ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3) * (34487124897 / 21474836480) := by
    exact mul_le_mul_of_nonneg_right hc (by norm_num)
  have hrat :
      (13256 : ℝ) / 10000
        ≤ (82548 : ℝ) / 100000 * (34487124897 / 21474836480) := by
    norm_num
  linarith [hmul, hI, hrat]

/-! ### Rational corollary -/

theorem three_quarters_two_thirds_ge : (33 : ℝ) / 40 ≤ ((3 : ℝ) / 4) ^ ((2 : ℝ) / 3) := by
  have hbase : (0 : ℝ) < 3 / 4 := by norm_num
  have hcube : ((33 : ℝ) / 40) ^ (3 : ℕ) ≤ (((3 : ℝ) / 4) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
    have : (((3 : ℝ) / 4) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = ((3 : ℝ) / 4) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (((3 : ℝ) / 4) ^ ((2 : ℝ) / 3)) 3,
        ← Real.rpow_mul hbase.le]
      norm_num
    rw [this]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

theorem three_quarters_eight_thirds_ge : (58 : ℝ) / 125 ≤ ((3 : ℝ) / 4) ^ ((8 : ℝ) / 3) := by
  have hbase : (0 : ℝ) < 3 / 4 := by norm_num
  have hcube : ((58 : ℝ) / 125) ^ (3 : ℕ) ≤ (((3 : ℝ) / 4) ^ ((8 : ℝ) / 3)) ^ (3 : ℕ) := by
    have : (((3 : ℝ) / 4) ^ ((8 : ℝ) / 3)) ^ (3 : ℕ) = ((3 : ℝ) / 4) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast (((3 : ℝ) / 4) ^ ((8 : ℝ) / 3)) 3,
        ← Real.rpow_mul hbase.le]
      norm_num
    rw [this]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

/-- `W₃ ≥ 13/10` — retained as a weak corollary of `W3_ge_k4`. -/
theorem W3_ge_rational : (13 : ℝ) / 10 ≤ W3 :=
  le_trans (by norm_num) W3_ge_k4

end LeanEhpD3.Quadratures
