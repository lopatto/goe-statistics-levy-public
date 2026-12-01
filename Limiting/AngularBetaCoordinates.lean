module

public import Limiting.AngularMomentWeight
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact change of variables for the normalized angular increment and its beta kernels. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- Project a positive increment to a convex-combination parameter. -/
def angularIncrementFraction (y : ℝ) : ℝ := y / (1 + y)

theorem sub_angularIncrementFraction {y : ℝ} (hy : 0 < y) :
    1 - angularIncrementFraction y = (1 + y)⁻¹ := by
  unfold angularIncrementFraction
  field_simp [show 1 + y ≠ 0 by linarith]
  ring

theorem image_angularIncrementFraction : angularIncrementFraction '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hY : 0 < y := hy
    have hS : 0 < 1 + y := by linarith
    exact ⟨div_pos hY hS, (div_lt_one hS).mpr (by linarith)⟩
  · intro hw
    have hW : 0 < 1 - w := sub_pos.mpr hw.2
    let y := w / (1 - w)
    have hy : 0 < y := div_pos hw.1 hW
    refine ⟨y, hy, ?_⟩
    have hOne : 1 + y = (1 - w)⁻¹ := by
      unfold y
      field_simp [hW.ne']
      ring
    unfold angularIncrementFraction
    rw [hOne, div_inv_eq_mul, show y = w / (1 - w) from rfl, div_mul_cancel₀ _ hW.ne']

theorem injOn_angularIncrementFraction : InjOn angularIncrementFraction (Ioi (0 : ℝ)) := by
  intro y hy z hz h
  have hy' : 0 < y := hy
  have hz' : 0 < z := hz
  have hY : 1 + y ≠ 0 := by linarith
  have hZ : 1 + z ≠ 0 := by linarith
  unfold angularIncrementFraction at h
  have hEq := (div_eq_div_iff hY hZ).mp h
  linarith [hEq]

theorem hasDerivAt_angularIncrementFraction {y : ℝ} (hy : 0 < y) :
    HasDerivAt angularIncrementFraction ((1 + y) ^ (-2 : ℝ)) y := by
  have hS : 0 < 1 + y := by linarith
  have h := (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) hS.ne'
  convert h using 1
  · rfl
  simp only [id_eq, one_mul, mul_one, Real.rpow_neg hS.le, Real.rpow_ofNat]
  rw [show 1 + y - y = 1 by ring, one_div]

theorem integral_angularIncrementFraction (F : ℝ → ℂ) :
    (∫ l in Ioo (0 : ℝ) 1, F l) = ∫ y in Ioi (0 : ℝ),
      (((1 + y) ^ (-2 : ℝ) : ℝ) : ℂ) * F (angularIncrementFraction y) := by
  rw [← image_angularIncrementFraction]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y hy => (hasDerivAt_angularIncrementFraction hy).hasDerivWithinAt) injOn_angularIncrementFraction]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [mem_Ioi.mp hy] : 0 ≤ 1 + y) _), Complex.real_smul]

private theorem angularIncrement_weight {β y : ℝ} (hy : 0 < y) :
    (1 + y) ^ (-2 : ℝ) * (angularIncrementFraction y ^ (-1 - β) *
      (1 - angularIncrementFraction y) ^ (β - 1)) = y ^ (-1 - β) := by
  let S := 1 + y
  have hS : 0 < S := by unfold S; linarith
  rw [sub_angularIncrementFraction hy]
  change S ^ (-2 : ℝ) * ((y / S) ^ (-1 - β) * S⁻¹ ^ (β - 1)) = _
  rw [Real.div_rpow hy.le hS.le, Real.inv_rpow hS.le, div_eq_mul_inv, ← Real.rpow_neg hS.le,
    ← Real.rpow_neg hS.le]
  calc
    _ = y ^ (-1 - β) * (S ^ (-2 : ℝ) * S ^ (-(-1 - β)) * S ^ (-(β - 1))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hS, ← Real.rpow_add hS, show (-2 : ℝ) + -(-1 - β) + -(β - 1) = 0 by ring,
        Real.rpow_zero, mul_one]

theorem integral_angularIncrement_to_beta {β : ℝ} (K : ℝ → ℂ) (x v : ℝ) :
    (∫ y in Ioi (0 : ℝ), (y ^ (-1 - β) : ℝ) •
      (K v - ((1 + y) ^ (-β) : ℝ) • K ((v + y * (1 - x)) / (1 + y)))) =
    ∫ l in Ioo (0 : ℝ) 1, (l ^ (-1 - β) * (1 - l) ^ (β - 1) : ℝ) •
      (K v - ((1 - l) ^ β : ℝ) • K ((1 - l) * v + l * (1 - x))) := by
  rw [integral_angularIncrementFraction]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hY : 0 < y := hy
  have hS : 0 < 1 + y := by linarith
  have hScale : (1 - angularIncrementFraction y) ^ β = (1 + y) ^ (-β) := by
    rw [sub_angularIncrementFraction hY, Real.inv_rpow hS.le, Real.rpow_neg hS.le]
  have hVal : (1 - angularIncrementFraction y) * v + angularIncrementFraction y * (1 - x) =
      (v + y * (1 - x)) / (1 + y) := by
    rw [sub_angularIncrementFraction hY]
    unfold angularIncrementFraction
    field_simp [hS.ne']
  dsimp only
  rw [hScale, hVal, ← Complex.real_smul, smul_smul, angularIncrement_weight hY]

end LevyProbe
