module

public import Limiting.AngularBetaCoordinates
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The beta density obtained by projecting the positive unit arc to the segment. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- The sum of the two coordinates in the direction at angle θ. -/
def angularAngleScale (θ : ℝ) : ℝ := Real.cos θ + Real.sin θ

/-- The real coordinate after projecting the unit direction to the normalized segment. -/
def angularAngleFraction (θ : ℝ) : ℝ := Real.cos θ / angularAngleScale θ

theorem one_le_angularAngleScale {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    1 ≤ angularAngleScale θ := by
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  unfold angularAngleScale
  apply (sq_le_sq₀ zero_le_one (add_nonneg hc hs)).mp
  nlinarith [Real.sin_sq_add_cos_sq θ, mul_nonneg hc hs]

theorem continuousOn_angularAngleFraction : ContinuousOn angularAngleFraction (Icc 0 (Real.pi / 2)) := by
  have hScale : Continuous angularAngleScale := Real.continuous_cos.add Real.continuous_sin
  exact Real.continuous_cos.continuousOn.div hScale.continuousOn
    (fun _ hθ => (zero_lt_one.trans_le (one_le_angularAngleScale hθ)).ne')

theorem sub_angularAngleFraction {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    1 - angularAngleFraction θ = Real.sin θ / angularAngleScale θ := by
  have hS := (zero_lt_one.trans_le (one_le_angularAngleScale hθ)).ne'
  unfold angularAngleFraction
  field_simp [hS]
  unfold angularAngleScale
  ring

theorem mem_Ioo_angularAngleFraction {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    angularAngleFraction θ ∈ Ioo 0 1 := by
  have hc := Real.cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hScale : 0 < angularAngleScale θ := add_pos hc hs
  exact ⟨div_pos hc hScale, (div_lt_one hScale).mpr (lt_add_of_pos_right _ hs)⟩

theorem hasDerivAt_angularAngleFraction {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    HasDerivAt angularAngleFraction (-(angularAngleScale θ ^ (-2 : ℝ))) θ := by
  have hS : 0 < angularAngleScale θ := zero_lt_one.trans_le (one_le_angularAngleScale hθ)
  have h := (Real.hasDerivAt_cos θ).div ((Real.hasDerivAt_cos θ).add (Real.hasDerivAt_sin θ)) hS.ne'
  convert h using 1
  · rfl
  have hOne : -Real.sin θ * (Real.cos θ + Real.sin θ) -
      Real.cos θ * (-Real.sin θ + Real.cos θ) = -1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.rpow_neg hS.le, Real.rpow_ofNat]
  change -((angularAngleScale θ ^ 2)⁻¹) =
    (-Real.sin θ * (Real.cos θ + Real.sin θ) - Real.cos θ * (-Real.sin θ + Real.cos θ)) /
      (angularAngleScale θ ^ 2)
  rw [hOne, neg_div, one_div]

theorem injOn_angularAngleFraction : InjOn angularAngleFraction (Ioo 0 (Real.pi / 2)) := by
  apply StrictAntiOn.injOn
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (continuousOn_angularAngleFraction.mono Ioo_subset_Icc_self) ?_
  intro θ hθ
  rw [interior_Ioo] at hθ
  have hScale : 0 < angularAngleScale θ := zero_lt_one.trans_le (one_le_angularAngleScale ⟨hθ.1.le, hθ.2.le⟩)
  rw [(hasDerivAt_angularAngleFraction ⟨hθ.1.le, hθ.2.le⟩).deriv]
  exact neg_neg_of_pos (Real.rpow_pos_of_pos hScale _)

theorem image_angularAngleFraction : angularAngleFraction '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨θ, hθ, rfl⟩
    exact mem_Ioo_angularAngleFraction hθ
  · intro x hx
    have hEnd₁ : angularAngleFraction 0 = 1 := by simp [angularAngleFraction, angularAngleScale]
    have hEnd₂ : angularAngleFraction (Real.pi / 2) = 0 := by simp [angularAngleFraction, angularAngleScale]
    have h := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      continuousOn_angularAngleFraction
    rw [hEnd₁, hEnd₂] at h
    obtain ⟨θ, hθ, hVal⟩ := h (Ioo_subset_Icc_self hx)
    refine ⟨θ, ⟨?_, ?_⟩, hVal⟩
    · refine lt_of_le_of_ne hθ.1 (fun hEq => ?_)
      rw [← hEq, hEnd₁] at hVal
      linarith [hx.2]
    · refine lt_of_le_of_ne hθ.2 (fun hEq => ?_)
      rw [hEq, hEnd₂] at hVal
      linarith [hx.1]

theorem integral_angularAngleFraction (F : ℝ → ℂ) :
    (∫ v in Ioo (0 : ℝ) 1, F v) = ∫ θ in Ioo 0 (Real.pi / 2),
      (angularAngleScale θ ^ (-2 : ℝ)) • F (angularAngleFraction θ) := by
  rw [← image_angularAngleFraction]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ hθ => (hasDerivAt_angularAngleFraction (Ioo_subset_Icc_self hθ)).hasDerivWithinAt)
    injOn_angularAngleFraction]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  have hS : 0 < angularAngleScale θ := zero_lt_one.trans_le
    (one_le_angularAngleScale (Ioo_subset_Icc_self hθ))
  dsimp only
  rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hS _)]

private theorem angularAngle_weight {β θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    Real.sin (2 * θ) ^ (β - 1) * angularAngleScale θ ^ (-2 * β) =
      2 ^ (β - 1) * (angularAngleScale θ ^ (-2 : ℝ) *
        (angularAngleFraction θ ^ (β - 1) * (1 - angularAngleFraction θ) ^ (β - 1))) := by
  let S := angularAngleScale θ
  let v := angularAngleFraction θ
  have hS : 0 < S := zero_lt_one.trans_le (one_le_angularAngleScale (Ioo_subset_Icc_self hθ))
  have hv := mem_Ioo_angularAngleFraction hθ
  have hv₀ : 0 < v := hv.1
  have hv₁ : 0 < 1 - v := sub_pos.mpr hv.2
  have hSin : Real.sin (2 * θ) = 2 * S ^ 2 * (v * (1 - v)) := by
    rw [Real.sin_two_mul, show 1 - v = Real.sin θ / S from sub_angularAngleFraction (Ioo_subset_Icc_self hθ)]
    change 2 * Real.sin θ * Real.cos θ = 2 * S ^ 2 * ((Real.cos θ / S) * (Real.sin θ / S))
    field_simp [hS.ne']
  change Real.sin (2 * θ) ^ (β - 1) * S ^ (-2 * β) =
    2 ^ (β - 1) * (S ^ (-2 : ℝ) * (v ^ (β - 1) * (1 - v) ^ (β - 1)))
  rw [hSin, Real.mul_rpow (by positivity : 0 ≤ 2 * S ^ 2) (mul_nonneg hv₀.le hv₁.le),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg S), Real.mul_rpow hv₀.le hv₁.le]
  have hP : (S ^ 2) ^ (β - 1) * S ^ (-2 * β) = S ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le, ← Real.rpow_add hS]
    congr 1
    push_cast
    ring
  linear_combination
    (2 : ℝ) ^ (β - 1) * (v ^ (β - 1) * (1 - v) ^ (β - 1)) * hP

theorem integral_angularAngle_to_beta {β : ℝ} (F : ℝ → ℂ) :
    (∫ θ in Ioo 0 (Real.pi / 2),
      (Real.sin (2 * θ) ^ (β - 1) * angularAngleScale θ ^ (-2 * β)) • F (angularAngleFraction θ)) =
    ((2 : ℝ) ^ (β - 1)) • ∫ v in Ioo (0 : ℝ) 1, (v ^ (β - 1) * (1 - v) ^ (β - 1) : ℝ) • F v := by
  rw [integral_angularAngleFraction, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  simp only [angularAngle_weight hθ, smul_smul]

end LevyProbe
