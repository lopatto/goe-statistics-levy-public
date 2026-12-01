module

public import Limiting.AngularRadialLayer
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The exact radial rescaling used to separate the angular and radial variables. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace LevyProbe

theorem dampedMomentIntegral_scale {β q l : ℝ} (hl : 0 < l) (A B : ℂ) :
    dampedMomentIntegral β q ((l : ℂ) * B) (((l ^ β : ℝ) : ℂ) * A) =
      ((l ^ (-q) : ℝ) : ℂ) * dampedMomentIntegral β q B A := by
  let F := dampedMomentKernel β q B A
  let c : ℂ := (l ^ (1 - q) : ℝ)
  have hR (t : ℝ) (ht : 0 < t) :
      dampedMomentKernel β q ((l : ℂ) * B) (((l ^ β : ℝ) : ℂ) * A) t = c * F (l * t) := by
    have hPower : l ^ (1 - q) * (l * t) ^ (q - 1) = t ^ (q - 1) := by
      rw [Real.mul_rpow hl.le ht.le, ← mul_assoc, ← Real.rpow_add hl,
        show 1 - q + (q - 1) = 0 by ring, Real.rpow_zero, one_mul]
    have hExp : -(t : ℂ) * ((l : ℂ) * B) - ((t ^ β : ℝ) : ℂ) * (((l ^ β : ℝ) : ℂ) * A) =
        -((l * t : ℝ) : ℂ) * B - ((((l * t) ^ β : ℝ) : ℂ)) * A := by
      rw [Real.mul_rpow hl.le ht.le, Complex.ofReal_mul (l ^ β) (t ^ β), Complex.ofReal_mul l t]
      ring
    unfold F dampedMomentKernel c
    rw [hExp, ← hPower, Complex.ofReal_mul, mul_assoc]
  unfold dampedMomentIntegral
  calc
    _ = ∫ t in Ioi (0 : ℝ), c * F (l * t) := setIntegral_congr_fun measurableSet_Ioi hR
    _ = c * ((l⁻¹ : ℝ) • ∫ t in Ioi (0 : ℝ), F t) := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi F 0 hl, mul_zero]
    _ = _ := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_neg_one, ← Real.rpow_add hl, show 1 - q + -1 = -q by ring]

theorem angularRadialLayer_scale {β l : ℝ} (hl : 0 < l) (A B : ℂ) :
    angularRadialLayer β (((l ^ β : ℝ) : ℂ) * A) ((l : ℂ) * B) =
      ((l ^ (-β) : ℝ) : ℂ) * angularRadialLayer β A B := by
  rw [angularRadialLayer, angularRadialLayer, dampedMomentIntegral_scale hl]
  ring

end LevyProbe
