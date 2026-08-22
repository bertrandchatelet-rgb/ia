import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Moments
import LeanEhpD3.TheoremD
import LeanEhpD3.Bounds

/-!
# Theorem C — Cardano–Chebyshev identity

For `x_j = ω^j P + ω^{-j} Q` one has `|x_j|² = a + ρ m_j` with
`a = |P|²+|Q|²`, `ρ = 2|P||Q|`, `m_j = cos(ψ + 2πj/3)`,
`ψ = arg(P Q̄)`.  Hence the sum of moduli is `TheoremD.Sigma`.
-/

namespace LeanEhpD3.TheoremC

open Complex Real
open scoped ComplexConjugate
open LeanEhpD3.Moments LeanEhpD3.TheoremD LeanEhpD3.TheoremDBounds

/-- Primitive cube root of unity `ω = exp(2πi/3)`. -/
noncomputable def omega : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ)) * I / 3)

theorem omega_exp_arg :
    (3 : ℂ) * ((2 * (Real.pi : ℂ)) * I / 3) = 2 * Real.pi * I := by
  ring

theorem omega_pow_three : omega ^ 3 = 1 := by
  simp only [omega]
  rw [← Complex.exp_nat_mul, Nat.cast_ofNat, omega_exp_arg]
  exact Complex.exp_two_pi_mul_I

theorem abs_omega : Complex.abs omega = 1 := by
  simp only [omega]
  have hre : ((2 * (Real.pi : ℂ)) * I / 3).re = 0 := by
    simp [div_eq_mul_inv, Complex.mul_re, Complex.I_re, Complex.I_im]
  rw [Complex.abs_exp, hre, Real.exp_zero]

theorem omega_ne_zero : omega ≠ 0 :=
  Complex.exp_ne_zero _

theorem omega_mul_sq : omega * omega ^ 2 = 1 := by
  have h : 1 + 2 = 3 := by norm_num
  calc omega * omega ^ 2 = omega ^ 1 * omega ^ 2 := by rw [pow_one]
    _ = omega ^ (1 + 2) := (pow_add _ _ _).symm
    _ = omega ^ 3 := by rw [h]
    _ = 1 := omega_pow_three

theorem omega_sq_mul : omega ^ 2 * omega = 1 := by
  rw [← pow_succ, show (2 : ℕ) + 1 = 3 by norm_num, omega_pow_three]

theorem omega_inv : omega⁻¹ = omega ^ 2 :=
  inv_eq_of_mul_eq_one_right omega_mul_sq

theorem abs_omega_pow (j : ℕ) : Complex.abs (omega ^ j) = 1 := by
  rw [map_pow, abs_omega, one_pow]

theorem omega_pow_three_mul (j : ℕ) : omega ^ (3 * j) = 1 := by
  rw [pow_mul, omega_pow_three, one_pow]

theorem omega_pow_add_two (j : ℕ) : omega ^ (2 * j) * omega ^ j = 1 := by
  have : 2 * j + j = 3 * j := by ring
  rw [← pow_add, this, omega_pow_three_mul]

theorem star_omega_pow_two (j : ℕ) : star (omega ^ (2 * j)) = omega ^ j := by
  have habs : Complex.abs (omega ^ (2 * j)) = 1 := abs_omega_pow _
  have hinv : (omega ^ (2 * j))⁻¹ = omega ^ j :=
    inv_eq_of_mul_eq_one_right (omega_pow_add_two j)
  have hmul : omega ^ (2 * j) * star (omega ^ (2 * j)) = 1 := by
    have h1 : star (omega ^ (2 * j)) = conj (omega ^ (2 * j)) := rfl
    rw [h1, Complex.mul_conj]
    have : Complex.normSq (omega ^ (2 * j)) = 1 := by
      rw [← Complex.sq_abs, habs, one_pow]
    rw [this]
    norm_num
  have : star (omega ^ (2 * j)) = (omega ^ (2 * j))⁻¹ :=
    (inv_eq_of_mul_eq_one_right hmul).symm
  rw [this, hinv]

/-- Cardano root `x_j = ω^j P + ω^{-j} Q`. -/
noncomputable def xj (P Q : ℂ) (j : ℕ) : ℂ :=
  omega ^ j * P + omega ^ (2 * j) * Q

/-- Mean radius `a = |P|² + |Q|²`. -/
noncomputable def aOf (P Q : ℂ) : ℝ :=
  Complex.abs P ^ 2 + Complex.abs Q ^ 2

/-- Oscillation `ρ = 2 |P| |Q|`. -/
noncomputable def rhoOf (P Q : ℂ) : ℝ :=
  2 * Complex.abs P * Complex.abs Q

/-- Cardano angle `ψ = arg(P Q̄)`. -/
noncomputable def psiOf (P Q : ℂ) : ℝ :=
  Complex.arg (P * star Q)

theorem rho_le_a (P Q : ℂ) : rhoOf P Q ≤ aOf P Q := by
  simp only [rhoOf, aOf]
  nlinarith [sq_nonneg (Complex.abs P - Complex.abs Q)]

theorem aOf_nonneg (P Q : ℂ) : 0 ≤ aOf P Q := by
  simp only [aOf]; positivity

theorem rhoOf_nonneg (P Q : ℂ) : 0 ≤ rhoOf P Q := by
  simp only [rhoOf]; positivity

/-- Polar form: `(e^{iθ} z).re = |z| cos(θ + arg z)`. -/
theorem re_exp_mul (θ : ℝ) (z : ℂ) :
    (Complex.exp (↑θ * I) * z).re = Complex.abs z * Real.cos (θ + Complex.arg z) := by
  have hexp : Complex.exp (↑θ * I) = ↑(Real.cos θ) + ↑(Real.sin θ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hL : (Complex.exp (↑θ * I) * z).re =
      Real.cos θ * z.re - Real.sin θ * z.im := by
    rw [hexp]
    have ha : ((↑(Real.cos θ) : ℂ) + ↑(Real.sin θ) * I).re = Real.cos θ := by
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
      ring
    have hb : ((↑(Real.cos θ) : ℂ) + ↑(Real.sin θ) * I).im = Real.sin θ := by
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    rw [mul_re, ha, hb]
  have hcos : Real.cos (θ + Complex.arg z) =
      Real.cos θ * Real.cos (Complex.arg z) -
        Real.sin θ * Real.sin (Complex.arg z) :=
    Real.cos_add _ _
  rw [hL, hcos]
  have hre : Complex.abs z * Real.cos (Complex.arg z) = z.re :=
    Complex.abs_mul_cos_arg z
  have him : Complex.abs z * Real.sin (Complex.arg z) = z.im :=
    Complex.abs_mul_sin_arg z
  have hdistrib :
      Complex.abs z *
          (Real.cos θ * Real.cos (Complex.arg z) -
            Real.sin θ * Real.sin (Complex.arg z)) =
        Real.cos θ * (Complex.abs z * Real.cos (Complex.arg z)) -
          Real.sin θ * (Complex.abs z * Real.sin (Complex.arg z)) := by
    ring
  rw [hdistrib, hre, him]

theorem two_j_cast (j : ℕ) : ((2 * j : ℕ) : ℂ) = 2 * (j : ℂ) := by
  simp

theorem omega_pow_eq_exp (j : ℕ) :
    omega ^ (2 * j) = Complex.exp (↑((4 : ℝ) * Real.pi * j / 3) * I) := by
  simp only [omega]
  have hcast : ((2 * j : ℕ) : ℂ) = (2 : ℂ) * (j : ℂ) := two_j_cast j
  have h : ((2 * j : ℕ) : ℂ) * ((2 * (Real.pi : ℂ)) * I / 3) =
      ↑((4 : ℝ) * Real.pi * j / 3) * I := by
    rw [hcast]
    simp
    ring
  rw [← Complex.exp_nat_mul, h]

theorem normSq_omega_mul (j : ℕ) (z : ℂ) :
    Complex.normSq (omega ^ j * z) = Complex.abs z ^ 2 := by
  rw [Complex.normSq_mul]
  have hω : Complex.normSq (omega ^ j) = 1 := by
    rw [← Complex.sq_abs, abs_omega_pow, one_pow]
  rw [hω, one_mul, ← Complex.sq_abs]

theorem a_add_rho_cos_nonneg (P Q : ℂ) (θ : ℝ) :
    0 ≤ aOf P Q + rhoOf P Q * Real.cos θ := by
  have ha := aOf_nonneg P Q
  have hr := rhoOf_nonneg P Q
  have hc : -1 ≤ Real.cos θ := neg_one_le_cos θ
  have hρa := rho_le_a P Q
  nlinarith [hc, hρa]

/-- Theorem C, single root: `|x_j|² = a + ρ cos(ψ + 4πj/3)`. -/
theorem abs_xj_sq (P Q : ℂ) (j : ℕ) :
    Complex.abs (xj P Q j) ^ 2 =
      aOf P Q + rhoOf P Q * Real.cos (psiOf P Q + (4 : ℝ) * Real.pi * j / 3) := by
  have habs : Complex.abs (xj P Q j) ^ 2 = Complex.normSq (xj P Q j) :=
    Complex.sq_abs _
  rw [habs, xj, Complex.normSq_add, normSq_omega_mul, normSq_omega_mul]
  have hstar : star (omega ^ (2 * j) * Q) = star Q * star (omega ^ (2 * j)) :=
    star_mul _ _
  have hprod :
      omega ^ j * P * star (omega ^ (2 * j) * Q) =
        omega ^ (2 * j) * (P * star Q) := by
    rw [hstar, star_omega_pow_two]
    ring
  have hre :
      (omega ^ (2 * j) * (P * star Q)).re =
        Complex.abs (P * star Q) *
          Real.cos ((4 : ℝ) * Real.pi * j / 3 + Complex.arg (P * star Q)) := by
    rw [omega_pow_eq_exp, re_exp_mul]
  have habsPQ : Complex.abs (P * star Q) = Complex.abs P * Complex.abs Q := by
    rw [map_mul]
    have : Complex.abs (star Q) = Complex.abs Q := Complex.abs_conj Q
    rw [this]
  have hgoal :
      Complex.abs P ^ 2 + Complex.abs Q ^ 2 +
          2 * (omega ^ (2 * j) * (P * star Q)).re =
        aOf P Q + rhoOf P Q *
          Real.cos (psiOf P Q + (4 : ℝ) * Real.pi * j / 3) := by
    rw [hre, habsPQ]
    simp only [aOf, rhoOf, psiOf]
    ring
  change Complex.abs P ^ 2 + Complex.abs Q ^ 2 +
      2 * (omega ^ j * P * star (omega ^ (2 * j) * Q)).re = _
  rw [hprod]
  exact hgoal

theorem abs_xj_eq_sqrt (P Q : ℂ) (j : ℕ) :
    Complex.abs (xj P Q j) =
      Real.sqrt (aOf P Q + rhoOf P Q *
        Real.cos (psiOf P Q + (4 : ℝ) * Real.pi * j / 3)) := by
  have hsq := abs_xj_sq P Q j
  have hnn : 0 ≤ aOf P Q + rhoOf P Q *
      Real.cos (psiOf P Q + (4 : ℝ) * Real.pi * j / 3) :=
    a_add_rho_cos_nonneg _ _ _
  have habs : 0 ≤ Complex.abs (xj P Q j) := Complex.abs.nonneg _
  exact ((Real.sqrt_eq_iff_mul_self_eq hnn habs).2 (by rw [← pow_two, hsq])).symm

theorem cos_four_zero (ψ : ℝ) :
    Real.cos (ψ + (4 : ℝ) * Real.pi * (0 : ℕ) / 3) = m0 ψ := by
  simp [m0]

theorem cos_four_one (ψ : ℝ) :
    Real.cos (ψ + (4 : ℝ) * Real.pi * (1 : ℕ) / 3) = m2 ψ := by
  simp only [m2]
  congr 1
  ring

theorem cos_four_two (ψ : ℝ) :
    Real.cos (ψ + (4 : ℝ) * Real.pi * (2 : ℕ) / 3) = m1 ψ := by
  have h : ψ + (4 : ℝ) * Real.pi * (2 : ℕ) / 3 =
      (ψ + (2 : ℝ) * Real.pi / 3) + 2 * Real.pi := by
    simp; ring
  rw [h, Real.cos_add_two_pi]
  simp only [m1]

theorem sqrt_a_mul {a ρ m : ℝ} (ha : 0 < a) (hs : -1 ≤ ρ * m / a) :
    √a * √(1 + ρ * m / a) = √(a + ρ * m) := by
  have h1 : 0 ≤ 1 + ρ * m / a := by linarith
  have hrew : a * (1 + ρ * m / a) = a + ρ * m := by
    field_simp [ha.ne']
  have h2 : 0 ≤ a + ρ * m := by
    rw [← hrew]
    exact mul_nonneg (le_of_lt ha) h1
  have hsq : (√a * √(1 + ρ * m / a)) ^ 2 = (√(a + ρ * m)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt h1, Real.sq_sqrt h2, hrew]
  exact (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq

/-- The three moduli sum to `TheoremD.Sigma`. -/
theorem sum_abs_eq_Sigma (P Q : ℂ) (ha : 0 < aOf P Q) :
    Complex.abs (xj P Q 0) + Complex.abs (xj P Q 1) + Complex.abs (xj P Q 2) =
      TheoremD.Sigma (rhoOf P Q) (aOf P Q) (psiOf P Q) := by
  have hρa := rho_le_a P Q
  have hρ0 := rhoOf_nonneg P Q
  obtain ⟨hs0, hs1, hs2⟩ :=
    TheoremD.s_ge_neg_one (ψ := psiOf P Q) ha hρ0 hρa
  have e0 := abs_xj_eq_sqrt P Q 0
  have e1 := abs_xj_eq_sqrt P Q 1
  have e2 := abs_xj_eq_sqrt P Q 2
  have f0 :
      √(aOf P Q + rhoOf P Q * m0 (psiOf P Q)) =
        √(aOf P Q) *
          √(1 + s0 (rhoOf P Q) (aOf P Q) (psiOf P Q)) := by
    simpa [s0] using
      (sqrt_a_mul (a := aOf P Q) (ρ := rhoOf P Q) (m := m0 (psiOf P Q)) ha
        (by simpa [s0] using hs0)).symm
  have f1 :
      √(aOf P Q + rhoOf P Q * m1 (psiOf P Q)) =
        √(aOf P Q) *
          √(1 + s1 (rhoOf P Q) (aOf P Q) (psiOf P Q)) := by
    simpa [s1] using
      (sqrt_a_mul (a := aOf P Q) (ρ := rhoOf P Q) (m := m1 (psiOf P Q)) ha
        (by simpa [s1] using hs1)).symm
  have f2 :
      √(aOf P Q + rhoOf P Q * m2 (psiOf P Q)) =
        √(aOf P Q) *
          √(1 + s2 (rhoOf P Q) (aOf P Q) (psiOf P Q)) := by
    simpa [s2] using
      (sqrt_a_mul (a := aOf P Q) (ρ := rhoOf P Q) (m := m2 (psiOf P Q)) ha
        (by simpa [s2] using hs2)).symm
  simp only [TheoremD.Sigma]
  rw [e0, e1, e2, cos_four_zero, cos_four_one, cos_four_two, f0, f1, f2]
  ring

/-- Sum of squared moduli equals `3a`. -/
theorem sum_abs_sq (P Q : ℂ) :
    Complex.abs (xj P Q 0) ^ 2 + Complex.abs (xj P Q 1) ^ 2 +
        Complex.abs (xj P Q 2) ^ 2 =
      3 * aOf P Q := by
  rw [abs_xj_sq, abs_xj_sq, abs_xj_sq, cos_four_zero, cos_four_one, cos_four_two]
  have hm := sum_m (psiOf P Q)
  have hperm : m0 (psiOf P Q) + m2 (psiOf P Q) + m1 (psiOf P Q) =
      m0 (psiOf P Q) + m1 (psiOf P Q) + m2 (psiOf P Q) := by ring
  calc
    aOf P Q + rhoOf P Q * m0 (psiOf P Q) +
          (aOf P Q + rhoOf P Q * m2 (psiOf P Q)) +
        (aOf P Q + rhoOf P Q * m1 (psiOf P Q))
        = 3 * aOf P Q +
            rhoOf P Q * (m0 (psiOf P Q) + m1 (psiOf P Q) + m2 (psiOf P Q)) := by
          ring
    _ = 3 * aOf P Q + rhoOf P Q * 0 := by rw [← hperm, hperm, hm]
    _ = 3 * aOf P Q := by ring

/-- If the radius bounds hold, the Cardano sum is at most `Ssharp g`. -/
theorem sum_abs_le_Ssharp {P Q : ℂ} {g : ℝ}
    (hg : 0 ≤ g) (hrho : rhoOf P Q = 2 * g)
    (ha : 0 < aOf P Q)
    (hunder : aUnder g ≤ aOf P Q) (hbar : aOf P Q ≤ aBar g) :
    Complex.abs (xj P Q 0) + Complex.abs (xj P Q 1) + Complex.abs (xj P Q 2) ≤
      Ssharp g := by
  have hSum := sum_abs_eq_Sigma P Q ha
  have hc : Real.cos (3 * psiOf P Q) ≤ 1 := Real.cos_le_one _
  have hle :=
    Sigma_le_Ssharp (ψ := psiOf P Q) hg ha hunder hbar hc
  rw [hSum, hrho]
  exact hle

end LeanEhpD3.TheoremC
