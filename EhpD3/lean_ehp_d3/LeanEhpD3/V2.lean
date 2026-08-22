import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import LeanEhpD3.IntegerBounds
import LeanEhpD3.LemmaP
import LeanEhpD3.LemmaW
import LeanEhpD3.Cw

/-!
# V2 — closed algebraic chain

`V2` reduces to `F ≥ 0`, which equals `𝒞(w) ≥ 0` (Lemma W), proved on `w ≤ 1/4`
i.e. `s ≥ 4^{1/3}`.
-/

namespace LeanEhpD3.V2

theorem v2_certificate : (69696 : Nat) > 68694 :=
  IntegerBounds.v2_int_gt

noncomputable def wMax : ℝ := 1 / 4
theorem wMax_value : wMax = 1 / 4 := rfl

noncomputable def w_of_s (t : ℝ) : ℝ := t ^ (-(3 : ℝ))
noncomputable def g_of_s (t : ℝ) : ℝ := (t ^ 3 - 1) / (3 * t ^ 2)

theorem g_of_s_matches_LemmaP
    {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (h : n ^ 3 - m ^ 3 = 1) :
    LemmaP.g m n = g_of_s (LemmaP.s m n) := by
  simpa [g_of_s] using LemmaP.g_of_s hm hn h

/-- Main V2 positivity on the threshold domain. -/
theorem V2_F_pos {s : ℝ} (hs : LemmaW.sThreshold ≤ s) :
    0 < LemmaW.F s (LemmaW.gOf s) :=
  LemmaW.F_pos_of_s_ge_threshold hs

/-- Equivalent form via `𝒞`. -/
theorem V2_C_pos {s : ℝ} (hs : LemmaW.sThreshold ≤ s) :
    0 < Cw.C (LemmaW.wOf s) := by
  have hs1 : 1 < s := lt_of_lt_of_le LemmaW.sThreshold_gt_one hs
  have hw0 : 0 ≤ LemmaW.wOf s := le_of_lt (LemmaW.w_mem_unit hs1).1
  exact Cw.C_pos hw0 (LemmaW.w_le_quarter_of_s hs)

end LeanEhpD3.V2
