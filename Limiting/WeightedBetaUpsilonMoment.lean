module

public import EntryLaw.SmallAlphaMomentTransform
public import Limiting.WeightedBetaUpsilonFactor

/-! Uniform angular moments for the positively bounded fixed-point branch. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- `estimategzfomega`: the positive profile floor gives a uniform bound on the
absolute moment without division by the spectral height. -/
theorem exists_norm_angularProfileAbsoluteMomentTransform_le_floor {β q a : ℝ}
    (hβ : 0 < β) (hq : 0 < q) (ha : 0 < a) :
    ∃ C > 0, ∀ (z : ℂ), 0 ≤ z.im → ∀ (F : AngularProfilePair),
      (∀ x : AngularSegment, a ≤ (F.1 x).re) →
      ‖angularProfileAbsoluteMomentTransform β q z F‖ ≤ C := by
  let J := ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * Real.exp (-(a * t ^ β))
  let W (θ : ℝ) := angularMomentWeight q θ
  let ν := volume.restrict (Ioo (0:ℝ) (Real.pi/2))
  let A := angularMomentCoefficient q
  let M := (∫ θ, W θ ∂ν) * J
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  have hw (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) : 0 ≤ W θ :=
    Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])).le _
  have hA : 0 ≤ A := by unfold A angularMomentCoefficient; positivity
  have hM : 0 ≤ M := mul_nonneg (setIntegral_nonneg measurableSet_Ioo hw) hJ
  refine ⟨A * M + 1, add_pos_of_nonneg_of_pos (mul_nonneg hA hM) zero_lt_one, ?_⟩
  intro z hz F hF
  let G := angularProfileHomogeneousExtension β F
  let Q := angularMomentRadial β q z G
  have hRay : Measurable angularRay := by unfold angularRay; fun_prop
  have hMeas : Measurable (fun θ : ℝ => G (angularRay θ)) :=
    (stronglyMeasurable_angularProfileHomogeneousExtension β stronglyMeasurable_const hRay).measurable
  have hFloor (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) : a ≤ (G (angularRay θ)).re :=
    lower_re_angularProfileHomogeneousExtension_of_arc hβ.le ha.le F hF (angularRayAsUnitArc hθ)
  have hR (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) : ‖Q θ‖ ≤ J := by
    change ‖dampedMomentIntegral β q (angularPairing (-Complex.I * z) (angularRay θ)) (G (angularRay θ))‖ ≤ J
    refine norm_dampedMomentIntegral_le_fractional hβ hq ha ?_ (hFloor θ hθ)
    obtain ⟨hre, him⟩ := angularRay_re_im_pos hθ
    rw [angularPairing_re]
    exact mul_nonneg (negI_mul_re_nonneg_weightedBeta hz) (add_nonneg hre.le him.le)
  have hQi := integrableOn_angularAbsoluteMomentTransform hβ hq hz ha.le (Or.inr ha) hMeas hFloor
  have hWi : Integrable W ν := integrableOn_angularMomentWeight hq
  have hMaj : ∀ᵐ θ ∂ν, ‖(W θ : ℂ) * Q θ‖ ≤ W θ * J := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [norm_mul, Complex.norm_of_nonneg (hw θ hθ)]
    exact mul_le_mul_of_nonneg_left (hR θ hθ) (hw θ hθ)
  change Integrable (fun θ : ℝ => (W θ : ℂ) * Q θ) ν at hQi
  have hBn : ‖∫ θ, (W θ : ℂ) * Q θ ∂ν‖ ≤ M := by
    refine (norm_integral_le_integral_norm _).trans ?_
    unfold M
    rw [← integral_mul_const]
    exact integral_mono_ae hQi.norm (hWi.mul_const _) hMaj
  change ‖(A : ℂ) * ∫ θ, (W θ : ℂ) * Q θ ∂ν‖ ≤ _
  rw [norm_mul, Complex.norm_of_nonneg hA]
  exact (mul_le_mul_of_nonneg_left hBn hA).trans (le_add_of_nonneg_right zero_le_one)

end LevyProbe
