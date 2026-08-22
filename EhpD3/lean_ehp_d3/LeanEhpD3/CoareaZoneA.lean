import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Bounds
import LeanEhpD3.Cardano
import LeanEhpD3.CoareaBound
import LeanEhpD3.CoareaOmega
import LeanEhpD3.CoareaPQ
import LeanEhpD3.LemmaP
import LeanEhpD3.LemmaW
import LeanEhpD3.TheoremC
import LeanEhpD3.TheoremM
import LeanEhpD3.V2

/-!
# Zone A — `Σ ≤ N_A` via Theorem M and V2
-/

namespace LeanEhpD3.CoareaZoneA

open Real
open LeanEhpD3.TheoremDBounds LeanEhpD3.LemmaW LeanEhpD3.LemmaP
open LeanEhpD3.CoareaBound LeanEhpD3.CoareaOmega
open LeanEhpD3.TheoremC LeanEhpD3.TheoremM LeanEhpD3.CoareaPQ

/-- Real Cardano summand `n = p₃^{1/3}`. -/
noncomputable def nOf (g : ℝ) : ℝ :=
  p3 g ^ ((1 : ℝ) / 3)

/-- Matching `m = (p₃ − 1)^{1/3}`. -/
noncomputable def mOf (g : ℝ) : ℝ :=
  (p3 g - 1) ^ ((1 : ℝ) / 3)

/-- Lemma P parameter `s = m² + mn + n²`. -/
noncomputable def sOf (g : ℝ) : ℝ :=
  mOf g ^ 2 + mOf g * nOf g + nOf g ^ 2

theorem p3_gt_one {g : ℝ} (hg : 0 < g) : 1 < p3 g := by
  simp only [p3]
  have : 1 < √(1 + 4 * g ^ 3) := by
    have h : (1 : ℝ) < 1 + 4 * g ^ 3 := by nlinarith [pow_pos hg 3]
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) h
    rwa [Real.sqrt_one] at this
  linarith

theorem nOf_pos {g : ℝ} (hg : 0 ≤ g) : 0 < nOf g := by
  have hp := p3_pos hg
  exact Real.rpow_pos_of_pos hp _

theorem mOf_nonneg {g : ℝ} (hg : 0 < g) : 0 ≤ mOf g :=
  Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt (p3_gt_one hg))) _

theorem nOf_pow {g : ℝ} (hg : 0 ≤ g) : nOf g ^ 3 = p3 g := by
  have hp := le_of_lt (p3_pos hg)
  rw [nOf, ← Real.rpow_natCast, ← Real.rpow_mul hp]
  norm_num

theorem mOf_pow {g : ℝ} (hg : 0 < g) : mOf g ^ 3 = p3 g - 1 := by
  have hp : 0 ≤ p3 g - 1 := le_of_lt (sub_pos.mpr (p3_gt_one hg))
  rw [mOf, ← Real.rpow_natCast, ← Real.rpow_mul hp]
  norm_num

theorem p3_mul_p3_sub {g : ℝ} (hg : 0 ≤ g) : p3 g * (p3 g - 1) = g ^ 3 := by
  simp only [p3]
  have hΔ : (√(1 + 4 * g ^ 3)) ^ 2 = 1 + 4 * g ^ 3 :=
    sq_sqrt (by nlinarith [pow_nonneg hg 3])
  have : ((1 + √(1 + 4 * g ^ 3)) / 2) * ((√(1 + 4 * g ^ 3) - 1) / 2) =
      ((√(1 + 4 * g ^ 3)) ^ 2 - 1) / 4 := by ring
  have hsub : (1 + √(1 + 4 * g ^ 3)) / 2 - 1 =
      (√(1 + 4 * g ^ 3) - 1) / 2 := by ring
  rw [hsub, this, hΔ]
  ring

theorem mOf_mul_nOf {g : ℝ} (hg : 0 < g) : mOf g * nOf g = g := by
  have hg0 : 0 ≤ g := le_of_lt hg
  have hP : 0 ≤ p3 g := le_of_lt (p3_pos hg0)
  have hM : 0 ≤ p3 g - 1 := le_of_lt (sub_pos.mpr (p3_gt_one hg))
  have : (mOf g * nOf g) ^ 3 = g ^ 3 := by
    rw [mul_pow, mOf_pow hg, nOf_pow hg0, mul_comm, p3_mul_p3_sub hg0]
  have hL : 0 ≤ mOf g * nOf g := mul_nonneg (mOf_nonneg hg) (le_of_lt (nOf_pos hg0))
  exact (pow_left_inj₀ hL hg0 (by norm_num : (3 : ℕ) ≠ 0)).mp this

theorem n_sub_m_cubes {g : ℝ} (hg : 0 < g) :
    nOf g ^ 3 - mOf g ^ 3 = 1 := by
  rw [nOf_pow (le_of_lt hg), mOf_pow hg]
  ring

theorem aBar_eq_sum_sq {g : ℝ} (hg : 0 < g) :
    aBar g = mOf g ^ 2 + nOf g ^ 2 := by
  have hn := nOf_pos (le_of_lt hg)
  have hmn := mOf_mul_nOf hg
  have hξ : nOf g ^ 2 = p3 g ^ ((2 : ℝ) / 3) := by
    have hp := le_of_lt (p3_pos (le_of_lt hg))
    rw [nOf, ← Real.rpow_natCast, ← Real.rpow_mul hp]
    norm_num
  have hquot : g ^ 2 / (nOf g ^ 2) = mOf g ^ 2 := by
    have hne := ne_of_gt (pow_pos hn 2)
    have hg2 : g ^ 2 = (mOf g * nOf g) ^ 2 := by rw [hmn]
    rw [hg2, mul_pow]
    exact mul_div_cancel_right₀ (mOf g ^ 2) hne
  have habar : aBar g =
      p3 g ^ ((2 : ℝ) / 3) + g ^ 2 / (p3 g ^ ((2 : ℝ) / 3)) :=
    rfl
  rw [habar, ← hξ, hquot]
  ring

theorem sOf_sub_g {g : ℝ} (hg : 0 < g) : sOf g - g = aBar g := by
  have hmn := mOf_mul_nOf hg
  simp only [sOf, aBar_eq_sum_sq hg]
  linarith [hmn]

theorem nOf_gt_one {g : ℝ} (hg : 0 < g) : 1 < nOf g := by
  have hn := nOf_pow (le_of_lt hg)
  have hp := p3_gt_one hg
  have h1 : (1 : ℝ) ^ 3 = 1 := by norm_num
  have : (1 : ℝ) ^ 3 < nOf g ^ 3 := by rwa [h1, hn]
  exact lt_of_pow_lt_pow_left₀ 3 (le_of_lt (nOf_pos (le_of_lt hg))) this

theorem sOf_gt_one {g : ℝ} (hg : 0 < g) : 1 < sOf g := by
  have hn := nOf_gt_one hg
  have hm := mOf_nonneg hg
  have hsq : 1 < nOf g ^ 2 := by
    nlinarith [hn]
  simp only [sOf]
  nlinarith [sq_nonneg (mOf g), mul_nonneg hm (le_of_lt (nOf_pos (le_of_lt hg)))]

theorem LemmaP_g_of_sOf {g : ℝ} (hg : 0 < g) :
    LemmaP.g (mOf g) (nOf g) = g := by
  simpa [LemmaP.g] using mOf_mul_nOf hg

theorem gOf_sOf {g : ℝ} (hg : 0 < g) :
    LemmaW.gOf (sOf g) = g := by
  have hn := nOf_pos (le_of_lt hg)
  have hcubes := n_sub_m_cubes hg
  have hmn := mOf_mul_nOf hg
  have hm0 : mOf g ≠ 0 := by
    intro h
    have : g = 0 := by
      have := hmn
      rw [h, zero_mul] at this
      exact this.symm
    exact (lt_irrefl _ (this ▸ hg)).elim
  have hmpos : 0 < mOf g := lt_of_le_of_ne (mOf_nonneg hg) (Ne.symm hm0)
  have := LemmaP.g_of_s hmpos hn hcubes
  have hs : LemmaP.s (mOf g) (nOf g) = sOf g := rfl
  rw [LemmaW.gOf, LemmaW.g_of_s, ← hs, ← this, LemmaP.g]
  exact hmn

theorem Asharp_sub_two_g {g : ℝ} (hg : 0 < g) :
    aBar g - 2 * g = 1 / sOf g ^ 2 := by
  have hn := nOf_pos (le_of_lt hg)
  have hm0 : mOf g ≠ 0 := by
    intro h
    have hmn := mOf_mul_nOf hg
    rw [h, zero_mul] at hmn
    exact (ne_of_gt hg) hmn.symm
  have hmpos : 0 < mOf g := lt_of_le_of_ne (mOf_nonneg hg) (Ne.symm hm0)
  have := LemmaP.A_sharp_sub_two_g hmpos hn (n_sub_m_cubes hg)
  have hs : LemmaP.s (mOf g) (nOf g) = sOf g := rfl
  have hg' : LemmaP.g (mOf g) (nOf g) = g := by
    simpa [LemmaP.g] using mOf_mul_nOf hg
  have hA : mOf g ^ 2 + nOf g ^ 2 = aBar g := (aBar_eq_sum_sq hg).symm
  rwa [hs, hg', hA] at this

theorem sOf_ge_threshold {g : ℝ}
    (hg : (4 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ g) (hg0 : 0 < g) :
    sThreshold ≤ sOf g := by
  have hs1 : 1 < sOf g := sOf_gt_one hg0
  have hgeq : LemmaW.gOf sThreshold ≤ LemmaW.gOf (sOf g) := by
    have hgth := LemmaW.g_at_threshold
    rw [gOf_sOf hg0, hgth] at *
    exact hg
  -- gOf increasing: if s < sThreshold then gOf s < gOf sThreshold
  have hmono : sThreshold ≤ sOf g := by
    by_contra h
    have hlt : sOf g < sThreshold := lt_of_not_ge h
    have hs0 : 0 < sOf g := by linarith
    have hst : 0 < sThreshold := LemmaW.sThreshold_pos
    -- gOf s = s/3 - 1/(3s²) is strictly increasing on (0,∞)
    have hform (t : ℝ) (ht : t ≠ 0) :
        LemmaW.gOf t = t / 3 - 1 / (3 * t ^ 2) := by
      simp only [LemmaW.gOf, LemmaW.g_of_s]
      field_simp [ht]
      ring
    have : LemmaW.gOf (sOf g) < LemmaW.gOf sThreshold := by
      rw [hform _ (ne_of_gt hs0), hform _ (ne_of_gt hst)]
      have h1 : sOf g / 3 < sThreshold / 3 := by linarith
      have h2 : 1 / (3 * sThreshold ^ 2) < 1 / (3 * sOf g ^ 2) := by
        have : sOf g ^ 2 < sThreshold ^ 2 := by nlinarith [hs1, hlt]
        have hden0 : 0 < 3 * sOf g ^ 2 := by positivity
        have hden1 : 0 < 3 * sThreshold ^ 2 := by positivity
        exact one_div_lt_one_div_of_lt hden0 (by nlinarith [this])
      linarith
    rw [gOf_sOf hg0, LemmaW.g_at_threshold] at this
    exact (not_le_of_gt this) hg
  exact hmono

theorem F_pos_of_g {g : ℝ}
    (hg : (4 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ g) (hg0 : 0 < g) :
    0 < LemmaW.F (sOf g) g := by
  have hs := sOf_ge_threshold hg hg0
  have hF := LemmaW.F_pos_of_s_ge_threshold hs
  rwa [gOf_sOf hg0] at hF

theorem three_neg_third_ge_four_neg_two_thirds :
    (4 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3)) := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hL : ((4 : ℝ) ^ (-((2 : ℝ) / 3))) ^ 3 = (1 : ℝ) / 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h4]
    norm_num
  have hR : ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 = (1 : ℝ) / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3]
    norm_num
  have hcmp : ((4 : ℝ) ^ (-((2 : ℝ) / 3))) ^ 3 ≤
      ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 := by
    rw [hL, hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) hcmp

theorem F_pos_of_zoneA {g : ℝ}
    (hg : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ g) (hg0 : 0 < g) :
    0 < LemmaW.F (sOf g) g :=
  F_pos_of_g (le_trans three_neg_third_ge_four_neg_two_thirds hg) hg0

/-- Squared zone-A majorant `N_A² = 12g + 2√3/√g + 1/(4g²)`. -/
theorem NA_sq {g : ℝ} (hg : 0 < g) :
    NA g ^ 2 = 12 * g + 2 * √3 / √g + 1 / (4 * g ^ 2) := by
  have h3g : 0 < 3 * g := by positivity
  have hg0 : 0 < √g := sqrt_pos.mpr hg
  have h3 : 0 < √3 := by positivity
  simp only [NA]
  have hcross : 2 * (2 * √(3 * g)) * (1 / (2 * g)) = 2 * √(3 * g) / g := by
    field_simp [ne_of_gt hg]
    ring
  have hsq : (2 * √(3 * g)) ^ 2 = 12 * g := by
    rw [mul_pow, Real.sq_sqrt h3g.le]
    ring
  have htail : (1 / (2 * g)) ^ 2 = 1 / (4 * g ^ 2) := by
    field_simp [ne_of_gt hg]
    ring
  have hmid : 2 * √(3 * g) / g = 2 * √3 / √g := by
    have hmul : √(3 * g) = √3 * √g := Real.sqrt_mul (by norm_num) g
    have hgsq : √g * √g = g := Real.mul_self_sqrt (le_of_lt hg)
    have hg2 : √g ≠ 0 := ne_of_gt hg0
    calc
      2 * √(3 * g) / g = 2 * (√3 * √g) / g := by rw [hmul]
      _ = 2 * (√3 * √g) / (√g * √g) := by rw [hgsq]
      _ = 2 * √3 / √g := by
        field_simp [hg2, ne_of_gt h3]
        have : 2 * (√3 * √g) * √g = 2 * √3 * (√g * √g) := by ring
        rw [this, hgsq]
  have hexp :
      (2 * √(3 * g) + 1 / (2 * g)) ^ 2 =
        (2 * √(3 * g)) ^ 2 + 2 * (2 * √(3 * g)) * (1 / (2 * g)) +
          (1 / (2 * g)) ^ 2 := by ring
  rw [hexp, hsq, hcross, htail, hmid]

/-- Paper identity: `6A♯ − 12g = 6/s²` along Lemma P. -/
theorem six_A_sub_twelve_g {g : ℝ} (hg : 0 < g) :
    6 * aBar g - 12 * g = 6 / sOf g ^ 2 := by
  have h := Asharp_sub_two_g hg
  have h6 : 6 * (aBar g - 2 * g) = 6 * (1 / sOf g ^ 2) := by rw [h]
  convert h6 using 1 <;> ring

/-- `F = N_A² − (6A♯ + 4/√A♯)` on the Lemma P curve. -/
theorem F_eq_NA_gap {g : ℝ} (hg : 0 < g) :
    LemmaW.F (sOf g) g = NA g ^ 2 - (6 * aBar g + 4 / √(aBar g)) := by
  have hs1 : 1 < sOf g := sOf_gt_one hg
  have hs0 : 0 < sOf g := by linarith
  have habar : 0 < aBar g := aBar_pos (le_of_lt hg)
  have hsg : sOf g - g = aBar g := sOf_sub_g hg
  have hF : LemmaW.F (sOf g) g =
      2 * √3 / √g + 1 / (4 * g ^ 2) - 6 / sOf g ^ 2 - 4 / √(sOf g - g) :=
    rfl
  have hNA := NA_sq hg
  have h6 := six_A_sub_twelve_g hg
  have hrew : 4 / √(sOf g - g) = 4 / √(aBar g) := by rw [hsg]
  calc
    LemmaW.F (sOf g) g
        = 2 * √3 / √g + 1 / (4 * g ^ 2) - 6 / sOf g ^ 2 - 4 / √(sOf g - g) :=
      hF
    _ = 12 * g + 2 * √3 / √g + 1 / (4 * g ^ 2)
          - (12 * g + 6 / sOf g ^ 2) - 4 / √(aBar g) := by
        rw [hrew]; ring
    _ = NA g ^ 2 - (6 * aBar g + 4 / √(aBar g)) := by
        rw [hNA]
        have : 12 * g + 6 / sOf g ^ 2 = 6 * aBar g := by
          linarith [h6]
        rw [this]
        ring

/-- V2 comparison: `6A♯ + 4/√A♯ ≤ N_A²` on zone A. -/
theorem mA_bound {g : ℝ}
    (hg : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ g) (hg0 : 0 < g) :
    6 * aBar g + 4 / √(aBar g) ≤ NA g ^ 2 := by
  have hF := F_pos_of_zoneA hg hg0
  have hid := F_eq_NA_gap hg0
  linarith [hF, hid]

theorem NA_pos {g : ℝ} (hg : 0 < g) : 0 < NA g := by
  simp only [NA]
  positivity

end LeanEhpD3.CoareaZoneA


