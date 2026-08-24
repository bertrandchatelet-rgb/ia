import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.DeltaRoute2

/-!
# Chord lemma (`proof_d3_en.md` Part VI §4)

For `0 ≤ x ≤ a < 1`,
`(1-x)^{-1/2} ≤ 1 + x/2 + μ(a) x²`.

With `t = √(1-y)`, the ratio `u(y)/y²` equals `(t+2)/(2t(t+1)²)` and
decreases in `t` on `(0,1)`, hence increases in `y`.
-/

namespace LeanEhpD3.DeltaRoute2

open Real

/-- Excess over the first-order Taylor polynomial. -/
noncomputable def u (y : ℝ) : ℝ :=
  (1 - y) ^ (-(1 : ℝ) / 2) - 1 - y / 2

theorem mu_eq_u_div_sq {a : ℝ} (_ha : a ≠ 0) :
    mu a = u a / a ^ 2 := by
  rfl

/-- Closed form after `y = 1 - t²`, for `0 < t < 1`. -/
theorem u_div_sq_of_sqrt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    u (1 - t ^ 2) / (1 - t ^ 2) ^ 2 = (t + 2) / (2 * t * (t + 1) ^ 2) := by
  have hypos : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [ht0.le]
  have hinv : (1 - (1 - t ^ 2)) ^ (-(1 : ℝ) / 2) = t⁻¹ := by
    have : (1 : ℝ) - (1 - t ^ 2) = t ^ 2 := by ring
    rw [this, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (sq_nonneg t), ← Real.sqrt_eq_rpow, Real.sqrt_sq ht0.le]
  simp only [u]
  rw [hinv]
  have ht1' : t ≠ -1 := by linarith
  field_simp [ht0.ne', hypos.ne', ht1']
  ring

/-- Cross-multiplication form of the `t`-comparison. -/
theorem phi_sqrt_cross {t s : ℝ} (ht0 : 0 < t) (hs0 : 0 < s) (hts : t ≤ s) :
    (s + 2) * (t * (t + 1) ^ 2) ≤ (t + 2) * (s * (s + 1) ^ 2) := by
  -- Expand: `(s-t)(s²t + 2s² + st² + 4st + 4s + 2t² + 4t + 2) ≥ 0`
  have hst : (0 : ℝ) ≤ s - t := by linarith
  have hpoly :
      (0 : ℝ) ≤
        s ^ 2 * t + 2 * s ^ 2 + s * t ^ 2 + 4 * s * t + 4 * s + 2 * t ^ 2 + 4 * t +
          2 := by
    positivity
  nlinarith [hst, hpoly, mul_nonneg hst hpoly]

theorem phi_sqrt_anti {t s : ℝ} (ht0 : 0 < t) (hs0 : 0 < s) (hts : t ≤ s)
    (_hs1 : s < 1) :
    (s + 2) / (2 * s * (s + 1) ^ 2) ≤ (t + 2) / (2 * t * (t + 1) ^ 2) := by
  have hden_t : (0 : ℝ) < 2 * t * (t + 1) ^ 2 := by positivity
  have hden_s : (0 : ℝ) < 2 * s * (s + 1) ^ 2 := by positivity
  have hcross := phi_sqrt_cross ht0 hs0 hts
  have : (s + 2) * (2 * t * (t + 1) ^ 2) ≤ (t + 2) * (2 * s * (s + 1) ^ 2) := by
    nlinarith [hcross]
  exact (div_le_div_iff₀ hden_s hden_t).mpr this

theorem u_div_sq_mono {x a : ℝ} (hx0 : 0 < x) (hxa : x ≤ a) (ha1 : a < 1) :
    u x / x ^ 2 ≤ u a / a ^ 2 := by
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le hx0 hxa
  have hx1 : x < 1 := lt_of_le_of_lt hxa ha1
  set tx := √(1 - x)
  set ta := √(1 - a)
  have htx0 : (0 : ℝ) < tx := Real.sqrt_pos.mpr (by linarith)
  have hta0 : (0 : ℝ) < ta := Real.sqrt_pos.mpr (by linarith)
  have htx1 : tx < 1 := by
    have : √(1 - x) < √(1 : ℝ) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    rwa [Real.sqrt_one] at this
  have hta_le_tx : ta ≤ tx := Real.sqrt_le_sqrt (by linarith)
  have hx_eq : x = 1 - tx ^ 2 := by
    dsimp [tx]; rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - x)]; ring
  have ha_eq : a = 1 - ta ^ 2 := by
    dsimp [ta]; rw [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - a)]; ring
  have hx_form : u x / x ^ 2 = (tx + 2) / (2 * tx * (tx + 1) ^ 2) := by
    rw [hx_eq]; exact u_div_sq_of_sqrt htx0 htx1
  have ha_form : u a / a ^ 2 = (ta + 2) / (2 * ta * (ta + 1) ^ 2) := by
    have hta1 : ta < 1 := lt_of_le_of_lt hta_le_tx htx1
    rw [ha_eq]; exact u_div_sq_of_sqrt hta0 hta1
  rw [hx_form, ha_form]
  exact phi_sqrt_anti hta0 htx0 hta_le_tx htx1

/-- **Chord lemma.** -/
theorem chord_lemma {a x : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ a) (ha0 : 0 < a)
    (ha1 : a < 1) :
    (1 - x) ^ (-(1 : ℝ) / 2) ≤ 1 + x / 2 + mu a * x ^ 2 := by
  rcases eq_or_lt_of_le hx0 with hx | hx
  · subst hx
    have hone : (1 : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by norm_num
    simp [hone]
  · have hμ : mu a = u a / a ^ 2 := mu_eq_u_div_sq ha0.ne'
    have hmono := u_div_sq_mono hx hxa ha1
    have : u x ≤ mu a * x ^ 2 := by
      rw [hμ]
      have h := (div_le_div_iff₀ (sq_pos_of_pos hx) (sq_pos_of_pos ha0)).mp hmono
      calc u x
          = u x * a ^ 2 / a ^ 2 := by field_simp [ha0.ne']
        _ ≤ u a * x ^ 2 / a ^ 2 :=
            div_le_div_of_nonneg_right h (sq_nonneg a)
        _ = (u a / a ^ 2) * x ^ 2 := by ring
    simp only [u] at this
    linarith

end LeanEhpD3.DeltaRoute2
