module

public import Gaussian.PoissonHeightComparisons
public import Gaussian.SpectralMeasurePoissonMass

/-! The two elementary Poisson inequalities converting trace bounds to counts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- Beyond horizontal distance D times the height, the Poisson kernel is
bounded by 2/D times its version at the larger height. -/
theorem spectralCauchyKernel_im_le_largeHeight_on_far {E η D : ℝ}
    (hη : 0 < η) (hD : 1 ≤ D) {x : ℝ} (hx : D*η ≤ |x-E|) :
    (spectralCauchyKernel ⟨E,η⟩ x).im ≤
      (2/D)*(spectralCauchyKernel ⟨E,D*η⟩ x).im := by
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hH : 0 < D*η := mul_pos hD₀ hη
  have hSq := (sq_le_sq₀ hH.le (abs_nonneg (x-E))).mpr hx
  rw [sq_abs] at hSq
  rw [spectralCauchyKernel_im_mk,spectralCauchyKernel_im_mk]
  have he : 2/D*((D*η)/((x-E)^2+(D*η)^2)) = 2*η/((x-E)^2+(D*η)^2) := by
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    field_simp [hD₀.ne', show (x-E)^2+(D*η)^2 ≠ 0 from (by positivity : 0 < (x-E)^2+(D*η)^2).ne']
  rw [he,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show 2*η*((x-E)^2+η^2) = η*(2*((x-E)^2+η^2)) by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [hSq,sq_nonneg η]) hη.le

/-- A positive imaginary Poisson value and an upper anchor produce local
mass on a ball of diameter twice the prescribed enlarged height. -/
theorem mul_sub_im_spectralMeasureStieltjes_le_mass_of_cutoff (μ : Measure ℝ)
    [IsFiniteMeasure μ] {E η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D) :
    η*((spectralMeasureStieltjes μ ⟨E,η⟩).im-
      (2/D)*(spectralMeasureStieltjes μ ⟨E,D*η⟩).im) ≤
        μ.real (Icc (E-D*η) (E+D*η)) := by
  let J := Icc (E-D*η) (E+D*η)
  let z : ℂ := ⟨E,η⟩
  let w : ℂ := ⟨E,D*η⟩
  let f := fun x => (spectralCauchyKernel z x).im
  let g := fun x => (spectralCauchyKernel w x).im
  have hd : 0 < D := zero_lt_one.trans_le hD
  have hw : 0 < w.im := mul_pos hd hη
  have hz : 0 < z.im := hη
  have hF : Integrable f μ :=
    Complex.imCLM.integrable_comp (integrable_spectralCauchyKernel μ hz)
  have hG : Integrable g μ :=
    Complex.imCLM.integrable_comp (integrable_spectralCauchyKernel μ hw)
  have hg (x : ℝ) : 0 ≤ g x := by unfold g; rw [spectralCauchyKernel_im]; positivity
  have hJ : MeasurableSet J := measurableSet_Icc
  have hPoint (x : ℝ) : f x ≤ J.indicator (fun _ => η⁻¹) x+(2/D)*g x := by
    by_cases hx : x ∈ J
    · rw [Set.indicator_of_mem hx]
      exact ((le_abs_self (f x)).trans ((Complex.abs_im_le_norm _).trans
        (norm_spectralCauchyKernel_le_inv_height hz x))).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (hg x)))
    · rw [Set.indicator_of_notMem hx,zero_add]
      have hh : D*η ≤ |x-E| := by
        by_contra! h'
        rw [abs_lt] at h'
        exact hx ⟨by linarith only [h'.1],by linarith only [h'.2]⟩
      exact spectralCauchyKernel_im_le_largeHeight_on_far hη hD hh
  have hInd : Integrable (J.indicator (fun _ => η⁻¹)) μ := (integrable_const _).indicator hJ
  have hh := integral_mono hF (hInd.add (hG.const_mul (2/D))) hPoint
  simp only [Pi.add_apply] at hh
  rw [integral_add hInd (hG.const_mul (2/D)),integral_const_mul,integral_indicator hJ,
    setIntegral_const,smul_eq_mul] at hh
  have hZ := integral_im (integrable_spectralCauchyKernel μ hz)
  have hW := integral_im (integrable_spectralCauchyKernel μ hw)
  change (∫ x, f x ∂μ) = (spectralMeasureStieltjes μ z).im at hZ
  change (∫ x, g x ∂μ) = (spectralMeasureStieltjes μ w).im at hW
  rw [hZ,hW] at hh
  change η*((spectralMeasureStieltjes μ z).im-(2/D)*(spectralMeasureStieltjes μ w).im) ≤ μ.real J
  rw [← le_div_iff₀' hη]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

/-- The converse transfer has no regularity assumption on the measure. -/
theorem measureReal_ball_le_two_mul_height_im_spectralMeasureStieltjes (μ : Measure ℝ)
    [IsFiniteMeasure μ] {E h : ℝ} (hh : 0 < h) :
    μ.real (Icc (E-h) (E+h)) ≤ 2*h*(spectralMeasureStieltjes μ ⟨E,h⟩).im := by
  have hBound := measureReal_heightBall_div_le_im_spectralMeasureStieltjes μ (w := ⟨E,h⟩) hh
  change μ.real (Icc (E-h) (E+h))/(2*h) ≤ (spectralMeasureStieltjes μ ⟨E,h⟩).im at hBound
  exact ((div_le_iff₀ (by positivity : 0 < 2*h)).mp hBound).trans_eq (by ring)

/-- The width of the ball and the scale of the Poisson kernel may be chosen
independently when deriving a lower bound. -/
theorem measureReal_ball_mul_poissonFloor_le_im_spectralMeasureStieltjes
    (μ : Measure ℝ) [IsFiniteMeasure μ] {E r η : ℝ} (hη : 0 < η) (hr : 0 ≤ r) :
    μ.real (Icc (E-r) (E+r))*(η/(r^2+η^2)) ≤ (spectralMeasureStieltjes μ ⟨E,η⟩).im := by
  let J := Icc (E-r) (E+r)
  let z : ℂ := ⟨E,η⟩
  let f := fun x => (spectralCauchyKernel z x).im
  let c := η/(r^2+η^2)
  have hz : 0 < z.im := hη
  have hF : Integrable f μ := Complex.imCLM.integrable_comp (integrable_spectralCauchyKernel μ hz)
  have hFPos (x : ℝ) : 0 ≤ f x := by unfold f; rw [spectralCauchyKernel_im]; positivity
  have hCore (x : ℝ) (hx : x ∈ J) : c ≤ f x := by
    have hDist : |x-E| ≤ r := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hSq := (sq_le_sq₀ (abs_nonneg _) hr).mpr hDist
    rw [sq_abs] at hSq
    unfold c f z
    rw [spectralCauchyKernel_im_mk]
    exact div_le_div_of_nonneg_left hη.le (by positivity) (add_le_add hSq le_rfl)
  have hQ := setIntegral_mono_on (integrableOn_const (C := c)) hF.integrableOn measurableSet_Icc hCore
  have hZ := integral_im (integrable_spectralCauchyKernel μ hz)
  change (∫ x, f x ∂μ) = (spectralMeasureStieltjes μ z).im at hZ
  rw [← hZ]
  have hLocal := hQ.trans (setIntegral_le_integral hF (ae_of_all _ hFPos))
  rwa [setIntegral_const,smul_eq_mul] at hLocal

end LevyProbe
