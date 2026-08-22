import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lemma ψ (V1) — exact power inequality

From `proof_d3_en.md` Part V §1.1.

The paper reduces `ψ(υ) ≤ (1/3)(υ-1)^{-5/6}` (`υ > 1`) to
`3(√t - t^{5/6}) ≤ 1 - t` for `t = 1 - 1/υ ∈ (0,1)`, then to
`psiPoly m ≤ 0` with `t = m^6`.

We prove the polynomial form and the `t`-form in full.
-/

namespace LeanEhpD3.LemmaPsi

open Real

/-- Cleared polynomial appearing in Lemma ψ. -/
def psiPoly (m : ℝ) : ℝ :=
  m ^ 6 - 3 * m ^ 5 + 3 * m ^ 3 - 1

theorem psiPoly_factor (m : ℝ) :
    psiPoly m = (m - 1) ^ 2 * (m + 1) * (m ^ 3 - 2 * m ^ 2 - m - 1) := by
  simp only [psiPoly]
  ring

theorem cubic_nonpos {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    m ^ 3 - 2 * m ^ 2 - m - 1 ≤ 0 := by
  have h2 : m ^ 2 * (m - 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith : m - 2 ≤ 0)
  nlinarith [sq_nonneg m, hm0, hm1, h2]

theorem psiPoly_nonpos {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    psiPoly m ≤ 0 := by
  rw [psiPoly_factor]
  have : 0 ≤ (m - 1) ^ 2 * (m + 1) :=
    mul_nonneg (sq_nonneg _) (by linarith : (0 : ℝ) ≤ m + 1)
  nlinarith [cubic_nonpos hm0 hm1]

/-- `3(m³ - m⁵) ≤ 1 - m⁶` on `[0,1]`. -/
theorem three_m_form {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (3 : ℝ) * (m ^ 3 - m ^ 5) ≤ 1 - m ^ 6 := by
  have := psiPoly_nonpos hm0 hm1
  simp only [psiPoly] at this
  linarith

theorem sqrt_m6 {m : ℝ} (hm0 : 0 ≤ m) : √(m ^ 6) = m ^ 3 := by
  have : m ^ 6 = (m ^ 3) ^ 2 := by ring
  rw [this, sqrt_sq (pow_nonneg hm0 3)]

theorem m6_rpow_five_sixths {m : ℝ} (hm0 : 0 ≤ m) :
    (m ^ 6) ^ ((5 : ℝ) / 6) = m ^ 5 := by
  calc
    (m ^ 6) ^ ((5 : ℝ) / 6)
        = (m ^ ((6 : ℕ) : ℝ)) ^ ((5 : ℝ) / 6) := by rw [Real.rpow_natCast]
    _ = m ^ (((6 : ℕ) : ℝ) * (5 / 6)) := by rw [← Real.rpow_mul hm0]
    _ = m ^ (5 : ℝ) := by norm_num
    _ = m ^ 5 := Real.rpow_natCast _ _

/-- Intermediate form with `t = m⁶`. -/
theorem three_sqrt_t_form {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (3 : ℝ) * (√(m ^ 6) - (m ^ 6) ^ ((5 : ℝ) / 6)) ≤ 1 - m ^ 6 := by
  rw [sqrt_m6 hm0, m6_rpow_five_sixths hm0]
  exact three_m_form hm0 hm1

/-- Reduced form of Lemma ψ: `3(√t - t^{5/6}) ≤ 1 - t` for `t ∈ [0,1]`. -/
theorem three_sqrt_t {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (3 : ℝ) * (√t - t ^ ((5 : ℝ) / 6)) ≤ 1 - t := by
  set m := t ^ ((1 : ℝ) / 6)
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 1 := by
    have := Real.rpow_le_rpow ht0 ht1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have h1 : (1 : ℝ) ^ ((1 : ℝ) / 6) = 1 := by norm_num
    rwa [h1] at this
  have hmt : m ^ 6 = t := by
    simp only [m]
    calc
      (t ^ ((1 : ℝ) / 6)) ^ 6
          = (t ^ ((1 : ℝ) / 6)) ^ ((6 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = t ^ (((1 : ℝ) / 6) * ((6 : ℕ) : ℝ)) := by rw [← Real.rpow_mul ht0]
      _ = t ^ (1 : ℝ) := by norm_num
      _ = t := Real.rpow_one _
  have hform := three_sqrt_t_form hm0 hm1
  have hsqrt : √t = √(m ^ 6) := by rw [← hmt]
  have h56 : t ^ ((5 : ℝ) / 6) = (m ^ 6) ^ ((5 : ℝ) / 6) := by rw [← hmt]
  calc
    (3 : ℝ) * (√t - t ^ ((5 : ℝ) / 6))
        = 3 * (√(m ^ 6) - (m ^ 6) ^ ((5 : ℝ) / 6)) := by rw [hsqrt, h56]
    _ ≤ 1 - m ^ 6 := hform
    _ = 1 - t := by rw [hmt]

/-- `ψ(υ)` as in the paper. -/
noncomputable def psi (υ : ℝ) : ℝ :=
  √υ * ((υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3)))

/-- Change of variable `t = 1 - 1/υ`. -/
noncomputable def tOf (υ : ℝ) : ℝ := 1 - υ⁻¹

theorem tOf_mem {υ : ℝ} (hυ : 1 < υ) : 0 < tOf υ ∧ tOf υ < 1 := by
  have hυ0 : 0 < υ := lt_trans (by norm_num) hυ
  simp only [tOf]
  constructor
  · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hυ)
  · have : 0 < υ⁻¹ := inv_pos.mpr hυ0
    linarith

/-- Lemma ψ in reduced `t`-coordinates (the form used throughout V1). -/
theorem lemma_psi_t {υ : ℝ} (hυ : 1 < υ) :
    (3 : ℝ) * (√(tOf υ) - (tOf υ) ^ ((5 : ℝ) / 6)) ≤ 1 - tOf υ := by
  have ⟨ht0, ht1⟩ := tOf_mem hυ
  exact three_sqrt_t (le_of_lt ht0) (le_of_lt ht1)

theorem upsilon_eq_inv {υ : ℝ} (hυ : 1 < υ) : υ = (1 - tOf υ)⁻¹ := by
  have : υ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hυ)
  simp only [tOf]
  field_simp

theorem upsilon_sub_one {υ : ℝ} (hυ : 1 < υ) : υ - 1 = υ * tOf υ := by
  have : υ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hυ)
  simp only [tOf]
  field_simp

/-- `ψ(υ) = υ^{1/6}(t^{-1/3} - 1)` with `t = tOf υ`. -/
theorem psi_eq_t_form {υ : ℝ} (hυ : 1 < υ) :
    psi υ = υ ^ ((1 : ℝ) / 6) * ((tOf υ) ^ (-((1 : ℝ) / 3)) - 1) := by
  have hυ0 : 0 < υ := lt_trans zero_lt_one hυ
  have ⟨ht0, _⟩ := tOf_mem hυ
  have hfac : (υ - 1) ^ (-((1 : ℝ) / 3)) =
      υ ^ (-((1 : ℝ) / 3)) * (tOf υ) ^ (-((1 : ℝ) / 3)) := by
    rw [upsilon_sub_one hυ, Real.mul_rpow (le_of_lt hυ0) (le_of_lt ht0)]
  simp only [psi]
  rw [hfac]
  have hdiff :
      υ ^ (-((1 : ℝ) / 3)) * (tOf υ) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3)) =
        υ ^ (-((1 : ℝ) / 3)) * ((tOf υ) ^ (-((1 : ℝ) / 3)) - 1) := by ring
  rw [hdiff, ← mul_assoc]
  have hpow : √υ * υ ^ (-((1 : ℝ) / 3)) = υ ^ ((1 : ℝ) / 6) := by
    rw [sqrt_eq_rpow, ← Real.rpow_add hυ0]
    ring_nf
  rw [hpow]

/-- `(υ-1)^{-5/6} = υ^{-5/6} t^{-5/6}`. -/
theorem upsilon_sub_one_rpow {υ : ℝ} (hυ : 1 < υ) :
    (υ - 1) ^ (-((5 : ℝ) / 6)) =
      υ ^ (-((5 : ℝ) / 6)) * (tOf υ) ^ (-((5 : ℝ) / 6)) := by
  have hυ0 : 0 < υ := lt_trans zero_lt_one hυ
  have ⟨ht0, _⟩ := tOf_mem hυ
  rw [upsilon_sub_one hυ, Real.mul_rpow (le_of_lt hυ0) (le_of_lt ht0)]

/-- Full Lemma ψ: `ψ(υ) ≤ (1/3)(υ-1)^{-5/6}` for `υ > 1`. -/
theorem lemma_psi {υ : ℝ} (hυ : 1 < υ) :
    psi υ ≤ (1 / 3) * (υ - 1) ^ (-((5 : ℝ) / 6)) := by
  have hυ0 : 0 < υ := lt_trans zero_lt_one hυ
  have ⟨ht0, ht1⟩ := tOf_mem hυ
  set t := tOf υ
  have htpos : 0 < t := ht0
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h3t := lemma_psi_t hυ
  -- Rewrite `√t - t^{5/6} = t^{5/6}(t^{-1/3} - 1)`.
  have hfac : √t - t ^ ((5 : ℝ) / 6) =
      t ^ ((5 : ℝ) / 6) * (t ^ (-((1 : ℝ) / 3)) - 1) := by
    have hsplit : √t = t ^ ((5 : ℝ) / 6) * t ^ (-((1 : ℝ) / 3)) := by
      rw [sqrt_eq_rpow, ← Real.rpow_add htpos]
      ring_nf
    calc
      √t - t ^ ((5 : ℝ) / 6)
          = t ^ ((5 : ℝ) / 6) * t ^ (-((1 : ℝ) / 3)) - t ^ ((5 : ℝ) / 6) := by rw [hsplit]
      _ = t ^ ((5 : ℝ) / 6) * (t ^ (-((1 : ℝ) / 3)) - 1) := by ring
  have hA : (3 : ℝ) * (t ^ ((5 : ℝ) / 6) * (t ^ (-((1 : ℝ) / 3)) - 1)) ≤ 1 - t := by
    rwa [← hfac]
  -- Hence `υ (t^{-1/3}-1) ≤ (1/3) t^{-5/6}`.
  have hB : υ * (t ^ (-((1 : ℝ) / 3)) - 1) ≤ (1 / 3) * t ^ (-((5 : ℝ) / 6)) := by
    have hυt : υ = (1 - t)⁻¹ := upsilon_eq_inv hυ
    have ht56pos : 0 < t ^ ((5 : ℝ) / 6) := by positivity
    have hden : 0 < 3 * t ^ ((5 : ℝ) / 6) := by positivity
    have hstep : t ^ (-((1 : ℝ) / 3)) - 1 ≤ (1 - t) / (3 * t ^ ((5 : ℝ) / 6)) := by
      have : 3 * t ^ ((5 : ℝ) / 6) * (t ^ (-((1 : ℝ) / 3)) - 1) ≤ 1 - t := by
        convert hA using 1; ring
      exact (le_div_iff₀ hden).mpr (by linarith)
    calc
      υ * (t ^ (-((1 : ℝ) / 3)) - 1)
          = (1 - t)⁻¹ * (t ^ (-((1 : ℝ) / 3)) - 1) := by rw [hυt]
      _ ≤ (1 - t)⁻¹ * ((1 - t) / (3 * t ^ ((5 : ℝ) / 6))) :=
        mul_le_mul_of_nonneg_left hstep (le_of_lt (inv_pos.mpr h1t))
      _ = 1 / (3 * t ^ ((5 : ℝ) / 6)) := by field_simp
      _ = (1 / 3) * (t ^ ((5 : ℝ) / 6))⁻¹ := by ring
      _ = (1 / 3) * t ^ (-((5 : ℝ) / 6)) := by rw [← Real.rpow_neg (le_of_lt htpos)]
  have hpsi : psi υ = υ ^ ((1 : ℝ) / 6) * (t ^ (-((1 : ℝ) / 3)) - 1) :=
    psi_eq_t_form hυ
  have hsplit : υ = υ ^ ((5 : ℝ) / 6) * υ ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hυ0, show (5 : ℝ) / 6 + (1 : ℝ) / 6 = (1 : ℝ) by norm_num,
      Real.rpow_one]
  -- `υ^{5/6} ψ = υ (t^{-1/3}-1)`.
  have hC : υ ^ ((5 : ℝ) / 6) * psi υ ≤ (1 / 3) * t ^ (-((5 : ℝ) / 6)) := by
    calc
      υ ^ ((5 : ℝ) / 6) * psi υ
          = υ ^ ((5 : ℝ) / 6) * (υ ^ ((1 : ℝ) / 6) * (t ^ (-((1 : ℝ) / 3)) - 1)) := by
            rw [hpsi]
      _ = (υ ^ ((5 : ℝ) / 6) * υ ^ ((1 : ℝ) / 6)) * (t ^ (-((1 : ℝ) / 3)) - 1) := by ring
      _ = υ * (t ^ (-((1 : ℝ) / 3)) - 1) := by rw [← hsplit]
      _ ≤ (1 / 3) * t ^ (-((5 : ℝ) / 6)) := hB
  have hυ56 : 0 < υ ^ ((5 : ℝ) / 6) := by positivity
  have hD : psi υ ≤ (1 / 3) * υ ^ (-((5 : ℝ) / 6)) * t ^ (-((5 : ℝ) / 6)) := by
    have hmul : psi υ * υ ^ ((5 : ℝ) / 6) ≤ (1 / 3) * t ^ (-((5 : ℝ) / 6)) := by
      rwa [mul_comm]
    have : psi υ ≤ ((1 / 3) * t ^ (-((5 : ℝ) / 6))) / υ ^ ((5 : ℝ) / 6) :=
      (le_div_iff₀ hυ56).mpr hmul
    calc
      psi υ ≤ ((1 / 3) * t ^ (-((5 : ℝ) / 6))) / υ ^ ((5 : ℝ) / 6) := this
      _ = (1 / 3) * t ^ (-((5 : ℝ) / 6)) * (υ ^ ((5 : ℝ) / 6))⁻¹ := by ring
      _ = (1 / 3) * t ^ (-((5 : ℝ) / 6)) * υ ^ (-((5 : ℝ) / 6)) := by
        rw [← Real.rpow_neg (le_of_lt hυ0)]
      _ = (1 / 3) * υ ^ (-((5 : ℝ) / 6)) * t ^ (-((5 : ℝ) / 6)) := by ring
  calc
    psi υ ≤ (1 / 3) * υ ^ (-((5 : ℝ) / 6)) * t ^ (-((5 : ℝ) / 6)) := hD
    _ = (1 / 3) * (υ ^ (-((5 : ℝ) / 6)) * t ^ (-((5 : ℝ) / 6))) := by ring
    _ = (1 / 3) * (υ - 1) ^ (-((5 : ℝ) / 6)) := by
      rw [← upsilon_sub_one_rpow hυ]

end LeanEhpD3.LemmaPsi
