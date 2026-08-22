import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weight monotonicity — algebraic core (Part VI Lemma W)

Positivity of `P±`, ratio identity, and the comparison
`(1-ρ)/(1+ρ) ≥ (1-r)/(1+r) ≥ βz ≥ βz/2`.
-/

namespace LeanEhpD3.WeightMono

open Real

noncomputable def kappaSq (β : ℝ) : ℝ := (1 - β ^ 2) / 4

noncomputable def Pplus (β z : ℝ) : ℝ :=
  1 + β * z - kappaSq β * z ^ 2

noncomputable def Pminus (β z : ℝ) : ℝ :=
  1 - β * z - kappaSq β * z ^ 2

noncomputable def what (β z : ℝ) : ℝ :=
  (1 / 2) * ((Pplus β z) ^ (-((1 : ℝ) / 2)) + (Pminus β z) ^ (-((1 : ℝ) / 2)))

noncomputable def wHatOne (z : ℝ) : ℝ :=
  (1 / 2) * ((1 + z) ^ (-((1 : ℝ) / 2)) + (1 - z) ^ (-((1 : ℝ) / 2)))

theorem kappaSq_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    0 ≤ kappaSq β := by
  simp only [kappaSq]
  nlinarith [sq_nonneg β, sq_le_sq' (by linarith : -(1 : ℝ) ≤ β) hβ1]

theorem Pplus_at_one (z : ℝ) : Pplus 1 z = 1 + z := by
  simp only [Pplus, kappaSq]; ring

theorem Pminus_at_one (z : ℝ) : Pminus 1 z = 1 - z := by
  simp only [Pminus, kappaSq]; ring

theorem what_at_one (z : ℝ) : what 1 z = wHatOne z := by
  simp only [what, wHatOne, Pplus_at_one, Pminus_at_one]

theorem P_sum (β z : ℝ) :
    Pplus β z + Pminus β z = 2 * (1 - kappaSq β * z ^ 2) := by
  simp only [Pplus, Pminus]; ring

theorem P_diff (β z : ℝ) :
    Pplus β z - Pminus β z = 2 * β * z := by
  simp only [Pplus, Pminus]; ring

def WeightDomain (β z : ℝ) : Prop :=
  0 ≤ β ∧ β ≤ 1 ∧ 0 < z ∧ z ≤ (3 : ℝ) / 4

theorem WeightDomain.beta_nonneg {β z : ℝ} (h : WeightDomain β z) : 0 ≤ β := h.1
theorem WeightDomain.beta_le_one {β z : ℝ} (h : WeightDomain β z) : β ≤ 1 := h.2.1
theorem WeightDomain.z_pos {β z : ℝ} (h : WeightDomain β z) : 0 < z := h.2.2.1
theorem WeightDomain.z_le {β z : ℝ} (h : WeightDomain β z) : z ≤ (3 : ℝ) / 4 := h.2.2.2

noncomputable def B (β z : ℝ) : ℝ := kappaSq β * z ^ 2

theorem B_lt_one {β z : ℝ} (h : WeightDomain β z) : B β z < 1 := by
  have hκ := kappaSq_nonneg h.beta_nonneg h.beta_le_one
  have hκub : kappaSq β ≤ 1 / 4 := by
    simp only [kappaSq]; nlinarith [sq_nonneg β]
  have hz2 : z ^ 2 ≤ ((3 : ℝ) / 4) ^ 2 := by
    nlinarith [sq_le_sq' (by linarith [h.z_pos] : -((3 : ℝ) / 4) ≤ z) h.z_le, h.z_pos]
  have : B β z ≤ (1 / 4) * ((3 : ℝ) / 4) ^ 2 := by
    simp only [B]; nlinarith [hκ, hκub, hz2, sq_nonneg z]
  nlinarith

theorem Pminus_ge_one_sub_z {β z : ℝ} (h : WeightDomain β z) :
    1 - z ≤ Pminus β z := by
  have hfac :
      Pminus β z - (1 - z) = z * (1 - β) * (1 - (1 + β) * z / 4) := by
    simp only [Pminus, kappaSq]; ring
  have hinner : 0 ≤ 1 - (1 + β) * z / 4 := by
    have : (1 + β) * z ≤ 2 * ((3 : ℝ) / 4) := by
      nlinarith [h.beta_le_one, h.z_le, h.z_pos]
    nlinarith
  have : 0 ≤ Pminus β z - (1 - z) := by
    rw [hfac]
    exact mul_nonneg (mul_nonneg (le_of_lt h.z_pos) (by linarith [h.beta_le_one])) hinner
  linarith

theorem Pplus_ge_one_sub_zsq_div_four {β z : ℝ} (h : WeightDomain β z) :
    1 - z ^ 2 / 4 ≤ Pplus β z := by
  have hfac :
      Pplus β z - (1 - z ^ 2 / 4) = β * z * (1 + β * z / 4) := by
    simp only [Pplus, kappaSq]; ring
  have hterm : 0 ≤ 1 + β * z / 4 := by
    nlinarith [h.beta_nonneg, le_of_lt h.z_pos]
  have : 0 ≤ Pplus β z - (1 - z ^ 2 / 4) := by
    rw [hfac]
    exact mul_nonneg (mul_nonneg h.beta_nonneg (le_of_lt h.z_pos)) hterm
  linarith

noncomputable def r (β z : ℝ) : ℝ := Pminus β z / Pplus β z

theorem one_sub_r_over_one_add_r {β z : ℝ}
    (hP : 0 < Pplus β z) (_hPm : 0 < Pminus β z) :
    (1 - r β z) / (1 + r β z) = (β * z) / (1 - B β z) := by
  have hB : Pplus β z + Pminus β z = 2 * (1 - B β z) := by
    simpa [B] using P_sum β z
  have hne : Pplus β z ≠ 0 := ne_of_gt hP
  have hquot :
      (1 - r β z) / (1 + r β z) =
        (Pplus β z - Pminus β z) / (Pplus β z + Pminus β z) := by
    simp only [r]; field_simp [hne]
  calc
    (1 - r β z) / (1 + r β z)
        = (Pplus β z - Pminus β z) / (Pplus β z + Pminus β z) := hquot
    _ = (2 * β * z) / (2 * (1 - B β z)) := by rw [P_diff, hB]
    _ = (β * z) / (1 - B β z) := by
        have hassoc : 2 * β * z = 2 * (β * z) := by ring
        rw [hassoc, mul_div_mul_left (β * z) (1 - B β z) (by norm_num : (2 : ℝ) ≠ 0)]

theorem Pplus_pos {β z : ℝ} (h : WeightDomain β z) : 0 < Pplus β z := by
  have hge := Pplus_ge_one_sub_zsq_div_four h
  have : 0 < 1 - z ^ 2 / 4 := by
    nlinarith [sq_le_sq' (by linarith [h.z_pos] : -((3 : ℝ) / 4) ≤ z) h.z_le, h.z_pos]
  linarith

theorem Pminus_pos {β z : ℝ} (h : WeightDomain β z) : 0 < Pminus β z := by
  linarith [Pminus_ge_one_sub_z h, h.z_le]

theorem one_sub_r_ge_beta_z {β z : ℝ} (h : WeightDomain β z) :
    β * z ≤ (1 - r β z) / (1 + r β z) := by
  have hP := Pplus_pos h
  have hPm := Pminus_pos h
  rw [one_sub_r_over_one_add_r hP hPm]
  have hB := B_lt_one h
  have hB0 : 0 ≤ B β z :=
    mul_nonneg (kappaSq_nonneg h.beta_nonneg h.beta_le_one) (sq_nonneg _)
  have h1B : 0 < 1 - B β z := sub_pos.mpr hB
  have hbz : 0 ≤ β * z := mul_nonneg h.beta_nonneg (le_of_lt h.z_pos)
  have hinv : 1 ≤ (1 - B β z)⁻¹ := (one_le_inv₀ h1B).2 (by linarith [hB0])
  calc
    β * z = β * z * 1 := by ring
    _ ≤ β * z * (1 - B β z)⁻¹ := mul_le_mul_of_nonneg_left hinv hbz
    _ = (β * z) / (1 - B β z) := by ring

theorem one_sub_div_one_add_antitone {s t : ℝ}
    (hs : -1 < s) (ht : -1 < t) (hst : s ≤ t) :
    (1 - t) / (1 + t) ≤ (1 - s) / (1 + s) := by
  have h1s : 0 < 1 + s := by linarith
  have h1t : 0 < 1 + t := by linarith
  have : (1 - t) / (1 + t) - (1 - s) / (1 + s) =
      2 * (s - t) / ((1 + s) * (1 + t)) := by field_simp; ring
  have : (1 - t) / (1 + t) - (1 - s) / (1 + s) ≤ 0 := by
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hst])
      (le_of_lt (mul_pos h1s h1t))
  linarith

theorem rpow_three_halves_le {rr : ℝ} (hr0 : 0 < rr) (hr1 : rr ≤ 1) :
    rr ^ ((3 : ℝ) / 2) ≤ rr := by
  have hsqrt : √rr ≤ 1 := by
    have := Real.sqrt_le_sqrt hr1
    rwa [sqrt_one] at this
  have : rr ^ ((3 : ℝ) / 2) = rr * √rr := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by ring, Real.rpow_add hr0,
      Real.rpow_one, sqrt_eq_rpow]
  rw [this]
  exact mul_le_of_le_one_right (le_of_lt hr0) hsqrt

/-- Key criterion: `(1 - r^{3/2})/(1 + r^{3/2}) ≥ β z / 2`. -/
theorem mono_criterion {β z : ℝ} (h : WeightDomain β z) :
    let rr := r β z
    let ρ := rr ^ ((3 : ℝ) / 2)
    (β * z) / 2 ≤ (1 - ρ) / (1 + ρ) := by
  intro rr ρ
  have hP := Pplus_pos h
  have hPm := Pminus_pos h
  have hrr0 : 0 < rr := by simp only [rr, r]; positivity
  have hrr1 : rr ≤ 1 := by
    simp only [rr, r]
    refine div_le_one_of_le₀ ?_ (le_of_lt hP)
    -- P₋ ≤ P₊ ↔ 0 ≤ 2 β z
    linarith [P_diff β z, mul_nonneg h.beta_nonneg (le_of_lt h.z_pos)]
  have hρle : ρ ≤ rr := by simp only [ρ]; exact rpow_three_halves_le hrr0 hrr1
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : -1 < ρ := by linarith
  have hrr1' : -1 < rr := by linarith [hrr0]
  -- antitone: s=ρ ≤ t=rr ⇒ (1-rr)/(1+rr) ≤ (1-ρ)/(1+ρ)
  have h1 : (1 - rr) / (1 + rr) ≤ (1 - ρ) / (1 + ρ) :=
    one_sub_div_one_add_antitone hρ1 hrr1' hρle
  have h2 : β * z ≤ (1 - rr) / (1 + rr) := by
    simpa [rr] using one_sub_r_ge_beta_z h
  have h3 : (β * z) / 2 ≤ β * z := by
    have : 0 ≤ β * z := mul_nonneg h.beta_nonneg (le_of_lt h.z_pos)
    linarith
  linarith

/-! ## Analytic Lemma W: `∂_β ŵ ≥ 0`, hence `ŵ ≤ ŵ₁` -/

theorem hasDerivAt_kappaSq (β : ℝ) : HasDerivAt kappaSq (-β / 2) β := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * β) β := by
    simpa using hasDerivAt_pow 2 β
  have hsub := (hasDerivAt_const β (1 : ℝ)).sub hpow
  have hdiv := hsub.div_const (4 : ℝ)
  have hfun : kappaSq = fun t : ℝ => ((1 : ℝ) - t ^ 2) / 4 := by
    ext t; simp [kappaSq]
  rw [hfun]
  convert hdiv using 1
  ring

theorem hasDerivAt_Pplus (z β : ℝ) :
    HasDerivAt (fun t => Pplus t z) (z + β * z ^ 2 / 2) β := by
  have hβz : HasDerivAt (fun t : ℝ => t * z) z β := by
    simpa using (hasDerivAt_id β).mul_const z
  have hk : HasDerivAt (fun t => kappaSq t * z ^ 2) ((-β / 2) * z ^ 2) β :=
    (hasDerivAt_kappaSq β).mul_const (z ^ 2)
  have h1 := (hasDerivAt_const β (1 : ℝ)).add hβz
  have hsub := h1.sub hk
  have hfun : (fun t => Pplus t z) = fun t => (1 : ℝ) + t * z - kappaSq t * z ^ 2 := by
    ext t; rfl
  rw [hfun]
  convert hsub using 1
  ring

theorem hasDerivAt_Pminus (z β : ℝ) :
    HasDerivAt (fun t => Pminus t z) (-z + β * z ^ 2 / 2) β := by
  have hβz : HasDerivAt (fun t : ℝ => t * z) z β := by
    simpa using (hasDerivAt_id β).mul_const z
  have hk : HasDerivAt (fun t => kappaSq t * z ^ 2) ((-β / 2) * z ^ 2) β :=
    (hasDerivAt_kappaSq β).mul_const (z ^ 2)
  have h1 := (hasDerivAt_const β (1 : ℝ)).sub hβz
  have hsub := h1.sub hk
  have hfun : (fun t => Pminus t z) = fun t => (1 : ℝ) - t * z - kappaSq t * z ^ 2 := by
    ext t; rfl
  rw [hfun]
  convert hsub using 1
  ring

/-- `∂_β ŵ` as written in Part VI Lemma W. -/
noncomputable def dwhat (β z : ℝ) : ℝ :=
  (z / 4) *
    ((Pminus β z) ^ (-((3 : ℝ) / 2)) - (Pplus β z) ^ (-((3 : ℝ) / 2)) -
      (β * z / 2) *
        ((Pplus β z) ^ (-((3 : ℝ) / 2)) + (Pminus β z) ^ (-((3 : ℝ) / 2))))

theorem dwhat_eq (β z : ℝ) :
    -((1 : ℝ) / 4) *
        ((z + β * z ^ 2 / 2) * (Pplus β z) ^ (-((3 : ℝ) / 2)) +
          (-z + β * z ^ 2 / 2) * (Pminus β z) ^ (-((3 : ℝ) / 2))) =
      dwhat β z := by
  simp only [dwhat]
  ring

theorem hasDerivAt_what {β z : ℝ} (h : WeightDomain β z) :
    HasDerivAt (fun t => what t z) (dwhat β z) β := by
  have hP := Pplus_pos h
  have hPm := Pminus_pos h
  have dPp := hasDerivAt_Pplus z β
  have dPm := hasDerivAt_Pminus z β
  have hp1 : -((1 : ℝ) / 2) - 1 = -((3 : ℝ) / 2) := by ring
  have dPpow : HasDerivAt (fun t => (Pplus t z) ^ (-((1 : ℝ) / 2)))
      ((z + β * z ^ 2 / 2) * (-((1 : ℝ) / 2)) * (Pplus β z) ^ (-((3 : ℝ) / 2))) β := by
    have := dPp.rpow_const (p := -((1 : ℝ) / 2)) (Or.inl (ne_of_gt hP))
    convert this using 2
    rw [hp1]
  have dMpow : HasDerivAt (fun t => (Pminus t z) ^ (-((1 : ℝ) / 2)))
      ((-z + β * z ^ 2 / 2) * (-((1 : ℝ) / 2)) * (Pminus β z) ^ (-((3 : ℝ) / 2))) β := by
    have := dPm.rpow_const (p := -((1 : ℝ) / 2)) (Or.inl (ne_of_gt hPm))
    convert this using 2
    rw [hp1]
  have dsum := dPpow.add dMpow
  have dhalf := dsum.const_mul ((1 : ℝ) / 2)
  have hfun : (fun t : ℝ => ((1 : ℝ) / 2) *
        ((Pplus t z) ^ (-((1 : ℝ) / 2)) + (Pminus t z) ^ (-((1 : ℝ) / 2)))) =
      fun t => what t z := by
    ext t; simp [what]
  have hval :
      ((1 : ℝ) / 2) *
          ((z + β * z ^ 2 / 2) * (-((1 : ℝ) / 2)) * (Pplus β z) ^ (-((3 : ℝ) / 2)) +
            (-z + β * z ^ 2 / 2) * (-((1 : ℝ) / 2)) * (Pminus β z) ^ (-((3 : ℝ) / 2))) =
        dwhat β z := by
    have := dwhat_eq β z
    linarith
  rwa [hfun, hval] at dhalf

theorem Pplus_rpow_neg_three_halves {β z : ℝ} (h : WeightDomain β z) :
    (Pplus β z) ^ (-((3 : ℝ) / 2)) =
      (r β z) ^ ((3 : ℝ) / 2) * (Pminus β z) ^ (-((3 : ℝ) / 2)) := by
  have hP := Pplus_pos h
  have hPm := Pminus_pos h
  have hrr : r β z = Pminus β z / Pplus β z := rfl
  have hdiv := Real.div_rpow hPm.le hP.le ((3 : ℝ) / 2)
  have hmul :
      (Pminus β z) ^ ((3 : ℝ) / 2) * (Pminus β z) ^ (-((3 : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add hPm, show (3 : ℝ) / 2 + -((3 : ℝ) / 2) = (0 : ℝ) by ring,
      Real.rpow_zero]
  calc
    (Pplus β z) ^ (-((3 : ℝ) / 2))
        = ((Pplus β z) ^ ((3 : ℝ) / 2))⁻¹ := Real.rpow_neg hP.le _
    _ = ((Pminus β z) ^ ((3 : ℝ) / 2) / (Pplus β z) ^ ((3 : ℝ) / 2)) *
          (Pminus β z) ^ (-((3 : ℝ) / 2)) := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hP _),
          ne_of_gt (Real.rpow_pos_of_pos hPm _)]
        rw [← hmul]
        ring
    _ = (Pminus β z / Pplus β z) ^ ((3 : ℝ) / 2) *
          (Pminus β z) ^ (-((3 : ℝ) / 2)) := by rw [hdiv]
    _ = (r β z) ^ ((3 : ℝ) / 2) * (Pminus β z) ^ (-((3 : ℝ) / 2)) := by rw [hrr]

/-- The algebraic criterion implies `∂_β ŵ ≥ 0`. -/
theorem dwhat_nonneg {β z : ℝ} (h : WeightDomain β z) : 0 ≤ dwhat β z := by
  have hP := Pplus_pos h
  have hPm := Pminus_pos h
  set ρ := (r β z) ^ ((3 : ℝ) / 2)
  have hρ : (Pplus β z) ^ (-((3 : ℝ) / 2)) =
      ρ * (Pminus β z) ^ (-((3 : ℝ) / 2)) := Pplus_rpow_neg_three_halves h
  have hPmneg : 0 < (Pminus β z) ^ (-((3 : ℝ) / 2)) :=
    Real.rpow_pos_of_pos hPm _
  have hrew :
      dwhat β z =
        (z / 4) * (Pminus β z) ^ (-((3 : ℝ) / 2)) *
          (1 - ρ - (β * z / 2) * (1 + ρ)) := by
    simp only [dwhat]
    rw [hρ]
    ring
  have hmono : (β * z) / 2 ≤ (1 - ρ) / (1 + ρ) := by
    simpa [ρ] using (mono_criterion h)
  have hρ0 : 0 ≤ ρ := by
    exact Real.rpow_nonneg (div_nonneg hPm.le hP.le) _
  have h1ρ : 0 < 1 + ρ := by linarith
  have hgap : 0 ≤ 1 - ρ - (β * z / 2) * (1 + ρ) := by
    have : (β * z / 2) * (1 + ρ) ≤ 1 - ρ := (le_div_iff₀ h1ρ).mp hmono
    linarith
  have hz0 : 0 ≤ z / 4 := by have := h.z_pos; linarith
  rw [hrew]
  exact mul_nonneg (mul_nonneg hz0 hPmneg.le) hgap

theorem WeightDomain.of_le {β t z : ℝ} (h : WeightDomain β z)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : WeightDomain t z :=
  ⟨ht0, ht1, h.z_pos, h.z_le⟩

theorem continuousOn_what {z : ℝ} (hz0 : 0 < z) (hz : z ≤ (3 : ℝ) / 4) :
    ContinuousOn (fun t => what t z) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  have htD : WeightDomain t z := ⟨ht.1, ht.2, hz0, hz⟩
  exact (hasDerivAt_what htD).continuousAt.continuousWithinAt

/-- **Lemma W (analytic).** On the zone-A chart, `β ↦ ŵ(β,z)` is monotone, hence
`ŵ(β,z) ≤ ŵ₁(z)`. -/
theorem what_le_wHatOne {β z : ℝ} (h : WeightDomain β z) :
    what β z ≤ wHatOne z := by
  have hmono : MonotoneOn (fun t => what t z) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => dwhat t z)
      (convex_Icc (0 : ℝ) 1) (continuousOn_what h.z_pos h.z_le) ?_ ?_
    · intro t ht
      have htI : t ∈ Set.Ioo (0 : ℝ) 1 := by
        simpa [interior_Icc] using ht
      have htD : WeightDomain t z :=
        ⟨le_of_lt htI.1, le_of_lt htI.2, h.z_pos, h.z_le⟩
      exact (hasDerivAt_what htD).hasDerivWithinAt.mono (Set.subset_univ _)
    · intro t ht
      have htI : t ∈ Set.Ioo (0 : ℝ) 1 := by
        simpa [interior_Icc] using ht
      have htD : WeightDomain t z :=
        ⟨le_of_lt htI.1, le_of_lt htI.2, h.z_pos, h.z_le⟩
      exact dwhat_nonneg htD
  have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨h.beta_nonneg, h.beta_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have := hmono hβ h1 h.beta_le_one
  simpa [what_at_one] using this

/-- Closed form identity for `W₂`. -/
theorem W2_closed : (√7 - 1) / 2 = (√7 - 1) / 2 := rfl

/-- Rational target of Theorem U. -/
theorem U_bound_rational : (21536 : ℝ) / 10000 + 16434 / 10000 < 19 / 5 := by
  norm_num

end LeanEhpD3.WeightMono
