module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The horizontal integration-by-parts split of the LSY deletion trace estimate. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace LevyProbe

/-- The square root of the Ward deletion envelope factors at positive height. -/
theorem sqrt_div_height_cube_eq {C y : ℝ} (hC : 0 ≤ C) (hy : 0 < y) :
    Real.sqrt (C/y^3) = Real.sqrt C*y^(-(3:ℝ)/2) := by
  have he : Real.sqrt (y^3) = y^((3:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hy.le]
    congr 1
    norm_num
  rw [Real.sqrt_div hC,he,show -(3:ℝ)/2 = -((3:ℝ)/2) by ring,Real.rpow_neg hy.le,div_eq_mul_inv]

/-- Multiplying the deletion envelope by the almost-analytic height
gives the integrable inverse square root used in the middle strip. -/
theorem height_mul_sqrt_div_height_cube_eq {C y : ℝ} (hC : 0 ≤ C) (hy : 0 < y) :
    y*Real.sqrt (C/y^3) = Real.sqrt C*y^(-(1:ℝ)/2) := by
  rw [sqrt_div_height_cube_eq hC hy,mul_left_comm]
  congr 1
  calc
    _ = y^(1:ℝ)*y^(-(3:ℝ)/2) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hy]; congr 1; norm_num

/-- The lower-strip integral of the height times the Ward envelope is
exactly the difference of the two square roots. -/
theorem intervalIntegral_height_mul_sqrt_div_height_cube
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, y*Real.sqrt (C/y^3)) =
      2*Real.sqrt C*(Real.sqrt b-Real.sqrt a) := by
  have hRep :
      (∫ y in a..b, y*Real.sqrt (C/y^3)) =
        ∫ y in a..b, Real.sqrt C*y^(-(1:ℝ)/2) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact height_mul_sqrt_div_height_cube_eq hC (ha.trans_le hy.1)
  rw [hRep,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num)),
    show -(1:ℝ)/2+1=(1:ℝ)/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  ring

/-- The upper-strip integral after horizontal integration by parts is
the difference of inverse square roots. -/
theorem intervalIntegral_sqrt_div_height_cube
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in a..b, Real.sqrt (C/y^3)) =
      2*Real.sqrt C*((Real.sqrt a)⁻¹-(Real.sqrt b)⁻¹) := by
  have hRep :
      (∫ y in a..b, Real.sqrt (C/y^3)) =
        ∫ y in a..b, Real.sqrt C*y^(-(3:ℝ)/2) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact sqrt_div_height_cube_eq hC (ha.trans_le hy.1)
  have h0 : (0:ℝ) ∉ [[a,b]] := by
    rw [uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  rw [hRep,intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by norm_num,h0⟩),
    show -(3:ℝ)/2+1=-((1:ℝ)/2) by norm_num,
    Real.rpow_neg (ha.le.trans hab),Real.rpow_neg ha.le,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  ring

end LevyProbe
