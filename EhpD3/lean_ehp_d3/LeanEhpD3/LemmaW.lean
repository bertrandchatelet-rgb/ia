import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.Cw

/-!
# Lemma W — `F` reduces to `𝒞(w)`

From `proof_d3_en.md` §2.2: for `s > 1`,
`(√g / (2 √3)) · F(s,g) = 𝒞(w)` with `g = (s³−1)/(3s²)`, `w = 1/s³`.
-/

namespace LeanEhpD3.LemmaW

open Real LeanEhpD3.Cw

/-- `g = (s³−1)/(3s²)` along the Lemma P curve. -/
noncomputable def g_of_s (s : ℝ) : ℝ := (s ^ 3 - 1) / (3 * s ^ 2)

noncomputable abbrev gOf (s : ℝ) : ℝ := g_of_s s
noncomputable def wOf (s : ℝ) : ℝ := 1 / s ^ 3

noncomputable def F (s g : ℝ) : ℝ :=
  2 * √3 / √g + 1 / (4 * g ^ 2) - 6 / s ^ 2 - 4 / √(s - g)

noncomputable def factor (g : ℝ) : ℝ := √g / (2 * √3)

/-! ## Identities (2.1) -/

theorem g_eq_s_one_sub_w {s : ℝ} (hs : s ≠ 0) :
    gOf s = s * (1 - wOf s) / 3 := by
  simp only [gOf, g_of_s, wOf]
  field_simp [hs]
  ring

theorem s_sub_g {s : ℝ} (hs : s ≠ 0) :
    s - gOf s = s * (2 + wOf s) / 3 := by
  rw [g_eq_s_one_sub_w hs]
  ring

theorem g_div_s_sub_g {s : ℝ} (hs : s ≠ 0) :
    gOf s / (s - gOf s) = (1 - wOf s) / (2 + wOf s) := by
  rw [g_eq_s_one_sub_w hs]
  have hden : s - s * (1 - wOf s) / 3 = s * (2 + wOf s) / 3 := by ring
  rw [hden]
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  field_simp [hs, h3]
  -- leftover: s(1-w)/(s(2+w)) = (1-w)/(2+w)
  exact mul_div_mul_left (1 - wOf s) (2 + wOf s) hs

theorem w_mem_unit {s : ℝ} (hs : 1 < s) :
    0 < wOf s ∧ wOf s < 1 := by
  have hs0 : 0 < s := by linarith
  have hs3 : 1 < s ^ 3 := by
    have := pow_lt_pow_left₀ hs (by norm_num : (0 : ℝ) ≤ 1)
      (by decide : (3 : ℕ) ≠ 0)
    simpa using this
  refine ⟨?_, ?_⟩
  · simp only [wOf]; positivity
  · simp only [wOf]
    exact (div_lt_one (pow_pos hs0 3)).mpr hs3

theorem g_pos {s : ℝ} (hs : 1 < s) : 0 < gOf s := by
  have hs0 : 0 < s := by linarith
  have hs3 : 1 < s ^ 3 := by
    have := pow_lt_pow_left₀ hs (by norm_num : (0 : ℝ) ≤ 1)
      (by decide : (3 : ℕ) ≠ 0)
    simpa using this
  simp only [gOf, g_of_s]
  apply div_pos
  · linarith
  · positivity

theorem s_sub_g_pos {s : ℝ} (hs : 1 < s) : 0 < s - gOf s := by
  have hs0 : 0 < s := by linarith
  have ⟨hw0, _⟩ := w_mem_unit hs
  rw [s_sub_g (ne_of_gt hs0)]
  positivity

/-! ## Term 1 -/

theorem term1 {g : ℝ} (hg : 0 < g) :
    factor g * (2 * √3 / √g) = 1 := by
  simp only [factor]
  have hg0 : √g ≠ 0 := (sqrt_pos.mpr hg).ne'
  have h3 : √3 ≠ 0 := by positivity
  field_simp [hg0, h3]

/-! ## Term 4 -/

theorem term4 {s : ℝ} (hs : 1 < s) :
    factor (gOf s) * (-4 / √(s - gOf s))
      = - (2 / √3) * √((1 - wOf s) / (2 + wOf s)) := by
  have hg := g_pos hs
  have hsg := s_sub_g_pos hs
  have hs0 : 0 < s := by linarith
  simp only [factor]
  have h3 : √3 ≠ 0 := by positivity
  have hg0 : √(gOf s) ≠ 0 := (sqrt_pos.mpr hg).ne'
  have hsg0 : √(s - gOf s) ≠ 0 := (sqrt_pos.mpr hsg).ne'
  have hL :
      √(gOf s) / (2 * √3) * (-4 / √(s - gOf s))
        = - (2 / √3) * (√(gOf s) / √(s - gOf s)) := by
    field_simp [h3, hg0, hsg0]
    ring
  have hsqrt :
      √(gOf s) / √(s - gOf s) = √(gOf s / (s - gOf s)) :=
    (sqrt_div (le_of_lt hg) (s - gOf s)).symm
  rw [hL, hsqrt, g_div_s_sub_g (ne_of_gt hs0)]

/-! ## Term 3 -/

theorem sqrt_g_div_s_sq {s : ℝ} (hs : 1 < s) :
    √(gOf s) / s ^ 2 = √(wOf s * (1 - wOf s) / 3) := by
  have hg := g_pos hs
  have hs0 : 0 < s := by linarith
  have ⟨hw0, hw1⟩ := w_mem_unit hs
  have hsne : s ≠ 0 := ne_of_gt hs0
  have hposL : 0 ≤ √(gOf s) / s ^ 2 := by positivity
  have hposR : 0 ≤ √(wOf s * (1 - wOf s) / 3) := sqrt_nonneg _
  refine (sq_eq_sq₀ hposL hposR).mp ?_
  have hL : (√(gOf s) / s ^ 2) ^ 2 = gOf s / s ^ 4 := by
    rw [div_pow, sq_sqrt (le_of_lt hg)]
    ring
  have hR : (√(wOf s * (1 - wOf s) / 3)) ^ 2
      = wOf s * (1 - wOf s) / 3 :=
    sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hw0) (by linarith)) (by norm_num))
  have heq : gOf s / s ^ 4 = wOf s * (1 - wOf s) / 3 := by
    rw [g_eq_s_one_sub_w hsne]
    simp only [wOf]
    field_simp [hsne]
    ring
  rw [hL, hR, heq]

theorem term3 {s : ℝ} (hs : 1 < s) :
    factor (gOf s) * (-6 / s ^ 2) = - √(wOf s * (1 - wOf s)) := by
  have hg := g_pos hs
  have ⟨hw0, hw1⟩ := w_mem_unit hs
  simp only [factor]
  have h3 : √3 ≠ 0 := by positivity
  have hL :
      √(gOf s) / (2 * √3) * (-6 / s ^ 2)
        = - √3 * (√(gOf s) / s ^ 2) := by
    have hquot : (3 : ℝ) / √3 = √3 := by
      field_simp [h3]
    calc
      √(gOf s) / (2 * √3) * (-6 / s ^ 2)
          = - 3 * √(gOf s) / (√3 * s ^ 2) := by ring
      _ = - (3 / √3) * (√(gOf s) / s ^ 2) := by ring
      _ = - √3 * (√(gOf s) / s ^ 2) := by rw [hquot]
  have hmul :
      √3 * √(wOf s * (1 - wOf s) / 3) = √(wOf s * (1 - wOf s)) := by
    have harg : 0 ≤ wOf s * (1 - wOf s) / 3 :=
      div_nonneg (mul_nonneg (le_of_lt hw0) (by linarith)) (by norm_num)
    rw [← sqrt_mul (by positivity : (0 : ℝ) ≤ 3)
      (wOf s * (1 - wOf s) / 3)]
    congr 1
    ring
  rw [hL, sqrt_g_div_s_sq hs]
  linarith [hmul]

/-! ## Term 2 -/

theorem three_rpow : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * √3 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem sqrt_w_eq {s : ℝ} (hs : 1 < s) :
    √(wOf s) = 1 / s ^ ((3 : ℝ) / 2) := by
  have hs0 : 0 < s := by linarith
  simp only [wOf]
  rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 1), sqrt_one]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs0)]
  norm_num

theorem g_mul_sqrt_g {s : ℝ} (hs : 1 < s) :
    gOf s * √(gOf s)
      = (s / 3) ^ ((3 : ℝ) / 2) * (1 - wOf s) ^ ((3 : ℝ) / 2) := by
  have hs0 : 0 < s := by linarith
  have ⟨_, hw1⟩ := w_mem_unit hs
  have h1mw : 0 < 1 - wOf s := by linarith
  have hg_form : gOf s = (s / 3) * (1 - wOf s) := by
    rw [g_eq_s_one_sub_w (ne_of_gt hs0)]; ring
  rw [hg_form]
  have hpos_s3 : 0 < s / 3 := by positivity
  have hsqrt :
      √((s / 3) * (1 - wOf s)) = √(s / 3) * √(1 - wOf s) :=
    sqrt_mul (le_of_lt hpos_s3) _
  have h3a : (s / 3) * √(s / 3) = (s / 3) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring,
      Real.rpow_add hpos_s3, Real.rpow_one]
  have h3b : (1 - wOf s) * √(1 - wOf s) = (1 - wOf s) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by ring,
      Real.rpow_add h1mw, Real.rpow_one]
  calc
    (s / 3) * (1 - wOf s) * √((s / 3) * (1 - wOf s))
        = (s / 3) * (1 - wOf s) * (√(s / 3) * √(1 - wOf s)) := by rw [hsqrt]
    _ = ((s / 3) * √(s / 3)) * ((1 - wOf s) * √(1 - wOf s)) := by ring
    _ = (s / 3) ^ ((3 : ℝ) / 2) * (1 - wOf s) ^ ((3 : ℝ) / 2) := by
        rw [h3a, h3b]

theorem term2_key {s : ℝ} (hs : 1 < s) :
    3 * √3 * √(wOf s) * (s / 3) ^ ((3 : ℝ) / 2) = 1 := by
  have hs0 : 0 < s := by linarith
  have h3 : √3 ≠ 0 := by positivity
  rw [sqrt_w_eq hs]
  have hdiv :
      (s / 3) ^ ((3 : ℝ) / 2) = s ^ ((3 : ℝ) / 2) / (3 * √3) := by
    rw [div_rpow (le_of_lt hs0) (by norm_num : (0 : ℝ) ≤ 3), three_rpow]
  rw [hdiv]
  have hs32 : s ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
  field_simp [h3, hs32]

theorem term2 {s : ℝ} (hs : 1 < s) :
    factor (gOf s) * (1 / (4 * gOf s ^ 2))
      = (3 / 8) * √(wOf s) / (1 - wOf s) ^ ((3 : ℝ) / 2) := by
  have hg := g_pos hs
  have ⟨_, hw1⟩ := w_mem_unit hs
  have h3 : √3 ≠ 0 := by positivity
  have hg0 : √(gOf s) ≠ 0 := (sqrt_pos.mpr hg).ne'
  have hgne : gOf s ≠ 0 := ne_of_gt hg
  simp only [factor]
  have hsq_div :
      gOf s ^ 2 / √(gOf s) = gOf s * √(gOf s) := by
    calc
      gOf s ^ 2 / √(gOf s) = gOf s * gOf s / √(gOf s) := by ring
      _ = gOf s * (gOf s / √(gOf s)) := by ring
      _ = gOf s * √(gOf s) := by
          have : gOf s / √(gOf s) = √(gOf s) := by
            field_simp [hg0]
          rw [this]
  have hL :
      √(gOf s) / (2 * √3) * (1 / (4 * gOf s ^ 2))
        = 1 / (8 * √3 * (gOf s * √(gOf s))) := by
    calc
      √(gOf s) / (2 * √3) * (1 / (4 * gOf s ^ 2))
          = √(gOf s) / (8 * √3 * gOf s ^ 2) := by ring
      _ = 1 / (8 * √3 * (gOf s ^ 2 / √(gOf s))) := by
          field_simp [hg0, h3, hgne]
      _ = 1 / (8 * √3 * (gOf s * √(gOf s))) := by rw [hsq_div]
  rw [hL]
  have hgs := g_mul_sqrt_g hs
  have hkey := term2_key hs
  have hpow : (1 - wOf s) ^ ((3 : ℝ) / 2) ≠ 0 := by
    have : 0 < 1 - wOf s := by linarith
    positivity
  have hden : 8 * √3 * (gOf s * √(gOf s)) ≠ 0 := by positivity
  refine (div_eq_div_iff hden hpow).mpr ?_
  have hcleared :
      (1 - wOf s) ^ ((3 : ℝ) / 2)
        = 3 * √3 * √(wOf s) * (gOf s * √(gOf s)) := by
    calc
      (1 - wOf s) ^ ((3 : ℝ) / 2)
          = 1 * (1 - wOf s) ^ ((3 : ℝ) / 2) := by ring
      _ = (3 * √3 * √(wOf s) * (s / 3) ^ ((3 : ℝ) / 2))
            * (1 - wOf s) ^ ((3 : ℝ) / 2) := by rw [hkey]
      _ = 3 * √3 * √(wOf s) *
            ((s / 3) ^ ((3 : ℝ) / 2) * (1 - wOf s) ^ ((3 : ℝ) / 2)) := by
          ring
      _ = 3 * √3 * √(wOf s) * (gOf s * √(gOf s)) := by rw [← hgs]
  calc
    (1 : ℝ) * (1 - wOf s) ^ ((3 : ℝ) / 2)
        = (1 - wOf s) ^ ((3 : ℝ) / 2) := by ring
    _ = 3 * √3 * √(wOf s) * (gOf s * √(gOf s)) := hcleared
    _ = (3 / 8) * √(wOf s) * (8 * √3 * (gOf s * √(gOf s))) := by ring

/-! ## Assemble -/

theorem factor_mul_F_eq_C {s : ℝ} (hs : 1 < s) :
    factor (gOf s) * F s (gOf s) = C (wOf s) := by
  have hg := g_pos hs
  have t1 := term1 hg
  have t2 := term2 hs
  have t3 := term3 hs
  have t4 := term4 hs
  simp only [F, C]
  calc
    factor (gOf s) *
        (2 * √3 / √(gOf s) + 1 / (4 * gOf s ^ 2)
          - 6 / s ^ 2 - 4 / √(s - gOf s))
        = factor (gOf s) * (2 * √3 / √(gOf s))
          + factor (gOf s) * (1 / (4 * gOf s ^ 2))
          + factor (gOf s) * (-6 / s ^ 2)
          + factor (gOf s) * (-4 / √(s - gOf s)) := by ring
    _ = 1
          + (3 / 8) * √(wOf s) / (1 - wOf s) ^ ((3 : ℝ) / 2)
          + (- √(wOf s * (1 - wOf s)))
          + (- (2 / √3) * √((1 - wOf s) / (2 + wOf s))) := by
        rw [t1, t2, t3, t4]
    _ = 1 + (3 / 8) * √(wOf s) / (1 - wOf s) ^ ((3 : ℝ) / 2)
          - √(wOf s * (1 - wOf s))
          - (2 / √3) * √((1 - wOf s) / (2 + wOf s)) := by ring

theorem factor_pos {g : ℝ} (hg : 0 < g) : 0 < factor g := by
  simp only [factor]
  apply div_pos
  · exact sqrt_pos.mpr hg
  · positivity

theorem F_nonneg_iff_C {s : ℝ} (hs : 1 < s) :
    0 ≤ F s (gOf s) ↔ 0 ≤ C (wOf s) := by
  have hg := g_pos hs
  have hf := factor_pos hg
  have hEq := factor_mul_F_eq_C hs
  constructor
  · intro hF
    have : 0 ≤ factor (gOf s) * F s (gOf s) :=
      mul_nonneg (le_of_lt hf) hF
    rwa [hEq] at this
  · intro hC
    have : 0 ≤ factor (gOf s) * F s (gOf s) := by rwa [hEq]
    exact (mul_nonneg_iff_of_pos_left hf).mp this

theorem F_pos_of_w_le_quarter {s : ℝ} (hs : 1 < s)
    (hw : wOf s ≤ 1 / 4) :
    0 < F s (gOf s) := by
  have hg := g_pos hs
  have hf := factor_pos hg
  have ⟨hw0, _⟩ := w_mem_unit hs
  have hC : 0 < C (wOf s) := Cw.C_pos (le_of_lt hw0) hw
  have hEq := factor_mul_F_eq_C hs
  have : 0 < factor (gOf s) * F s (gOf s) := by rwa [hEq]
  exact pos_of_mul_pos_right this (le_of_lt hf)


/-! ## Domain: `s ≥ 4^{1/3}` ⇒ `w ≤ 1/4` -/

noncomputable def sThreshold : ℝ := (4 : ℝ) ^ ((1 : ℝ) / 3)

theorem four_cubed :
    ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

theorem sThreshold_gt_one : 1 < sThreshold := by
  simpa [sThreshold] using
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 3)

theorem sThreshold_pos : 0 < sThreshold :=
  lt_trans (by norm_num) sThreshold_gt_one

theorem wOf_sThreshold : wOf sThreshold = 1 / 4 := by
  simp only [wOf, sThreshold, four_cubed]

theorem w_le_quarter_of_s {s : ℝ} (hs : sThreshold ≤ s) :
    wOf s ≤ 1 / 4 := by
  have hs0 : 0 < s := lt_of_lt_of_le sThreshold_pos hs
  have hs3 : 0 < s ^ 3 := pow_pos hs0 3
  have h43 : (4 : ℝ) ≤ s ^ 3 := by
    calc
      (4 : ℝ) = sThreshold ^ 3 := by simp only [sThreshold, four_cubed]
      _ ≤ s ^ 3 := pow_le_pow_left₀ (le_of_lt sThreshold_pos) hs 3
  have : 1 / s ^ 3 ≤ 1 / 4 :=
    (one_div_le_one_div hs3 (by norm_num : (0 : ℝ) < 4)).mpr h43
  simpa [wOf] using this

theorem s_ge_threshold_of_w {s : ℝ} (hs0 : 0 < s) (hw : wOf s ≤ 1 / 4) :
    sThreshold ≤ s := by
  have hs3 : 0 < s ^ 3 := pow_pos hs0 3
  have h43 : (4 : ℝ) ≤ s ^ 3 :=
    (one_div_le_one_div hs3 (by norm_num : (0 : ℝ) < 4)).mp (by simpa [wOf] using hw)
  have hs_eq : (s ^ 3) ^ ((1 : ℝ) / 3) = s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs0)]
    norm_num
  calc
    sThreshold = (4 : ℝ) ^ ((1 : ℝ) / 3) := rfl
    _ ≤ (s ^ 3) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by norm_num) h43 (by norm_num)
    _ = s := hs_eq

theorem F_pos_of_s_ge_threshold {s : ℝ} (hs : sThreshold ≤ s) :
    0 < F s (gOf s) := by
  have hs1 : 1 < s := lt_of_lt_of_le sThreshold_gt_one hs
  exact F_pos_of_w_le_quarter hs1 (w_le_quarter_of_s hs)

theorem g_at_threshold :
    gOf sThreshold = (4 : ℝ) ^ (-((2 : ℝ) / 3)) := by
  simp only [gOf, g_of_s, sThreshold]
  have h4 := four_cubed
  have h42 : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (4 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4, h42]
  have hpos : (4 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
  have h31 : (4 - 1 : ℝ) = 3 := by norm_num
  rw [h31]
  have hnonneg : (0 : ℝ) ≤ 4 := by norm_num
  calc
    (3 : ℝ) / (3 * (4 : ℝ) ^ ((2 : ℝ) / 3))
        = 1 / (4 : ℝ) ^ ((2 : ℝ) / 3) := by field_simp [hpos]
    _ = ((4 : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := (inv_eq_one_div _).symm
    _ = (4 : ℝ) ^ (-((2 : ℝ) / 3)) := (Real.rpow_neg hnonneg _).symm

end LeanEhpD3.LemmaW
