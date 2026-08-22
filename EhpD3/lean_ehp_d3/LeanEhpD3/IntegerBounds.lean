/-!
# Integer inequalities used in the analytic closure (Part VII of `proof_d3_en.md`)
-/

namespace LeanEhpD3.IntegerBounds

/-- V2 integer comparison from the positivity certificate. -/
theorem v2_int_gt : (69696 : Nat) > 68694 := by
  decide

/-- V3 integer comparison from the rational bound on `Z`. -/
theorem v3_int_lt : (9328657578 : Nat) < 9375000000 := by
  decide

/-- `19 > 18` (used when writing `U < 19/5`). -/
theorem nineteen_gt_eighteen : (19 : Nat) > 18 := by
  decide

/-- `3^{-1/3} < 693362/10^6` via `693362³ > 10¹⁸/3`. -/
theorem three_cbrt_int : (693362 : Nat) ^ 3 > 10 ^ 18 / 3 := by
  decide

end LeanEhpD3.IntegerBounds
