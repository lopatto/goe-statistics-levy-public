module

public import Gaussian.FreeSpectralMeasureHolomorphic
public import Gaussian.SpectralMeasureFreeCDF

/-! The normalization and exact height derivative of the positive-height free cumulative. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The logarithmic cumulative along the vertical line through an energy. -/
def verticalFreeSpectralMeasureCDF (μ : Measure ℝ) (t E η : ℝ) : ℝ :=
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  spectralMeasureFreeCDFAt μ t z (freeSpectralMeasureStieltjes μ t z)

/-- At large height all probability spectral CDFs have the same one-half normalization. -/
theorem tendsto_verticalFreeSpectralMeasureCDF_atTop (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) (E : ℝ) :
    Tendsto (verticalFreeSpectralMeasureCDF μ t E) atTop (𝓝 (1/2 : ℝ)) := by
  let z := fun η : ℝ => (E : ℂ)+(η : ℂ)*Complex.I
  let m := fun η : ℝ => freeSpectralMeasureStieltjes μ t (z η)
  let w := fun η : ℝ => z η+(t : ℂ)*m η
  have hPos := eventually_gt_atTop (0 : ℝ)
  have hz (η : ℝ) : (z η).im = η := by simp [z,Complex.mul_im]
  have hm : Tendsto m atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
    exact hPos.mono fun η hη => by
      change ‖freeSpectralMeasureStieltjes μ t (z η)‖ ≤ η⁻¹
      have h := norm_freeSpectralMeasureStieltjes_le_inv_height μ ht (z := z η) (by rwa [hz])
      rw [hz] at h
      exact h
  have hInv : Tendsto (fun η : ℝ => ((η⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0))
    simpa only [Function.comp_def,Complex.ofReal_zero] using h
  have hMain : Tendsto (fun η : ℝ => ((η : ℂ)*Complex.I)*((η⁻¹ : ℝ) : ℂ)) atTop (𝓝 Complex.I) := by
    refine tendsto_const_nhds.congr' (hPos.mono fun η hη => ?_)
    change Complex.I = (η : ℂ)*Complex.I*((η⁻¹ : ℝ) : ℂ)
    rw [Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hη.ne']
  have hPoint (x : ℝ) : Tendsto (fun η => affineLogArgument id (fun _ => 0) 0 (w η) x)
      atTop (𝓝 (Real.pi/2)) := by
    let g := fun η => (w η-(x : ℂ))*((η⁻¹ : ℝ) : ℂ)
    have hAux : Tendsto (fun η => ((E : ℂ)+(t : ℂ)*m η-(x : ℂ))*((η⁻¹ : ℝ) : ℂ))
        atTop (𝓝 0) := by
      have h := (((hm.const_mul (t : ℂ)).const_add (E : ℂ)).sub_const (x : ℂ)).mul hInv
      simpa only [mul_zero] using h
    have hG : Tendsto g atTop (𝓝 Complex.I) := by
      refine (by simpa only [add_zero] using hMain.add hAux : Tendsto
        (fun η : ℝ => ((η : ℂ)*Complex.I)*((η⁻¹ : ℝ) : ℂ)+
          ((E : ℂ)+(t : ℂ)*m η-(x : ℂ))*((η⁻¹ : ℝ) : ℂ)) atTop (𝓝 Complex.I)).congr' ?_
      exact Eventually.of_forall (fun η => by unfold g w z; ring)
    have hI : Complex.I ∈ Complex.slitPlane := Or.inr (by simp)
    have hArg := (Complex.continuousAt_arg hI).tendsto.comp hG
    change Tendsto (fun y => (g y).arg) atTop (𝓝 Complex.I.arg) at hArg
    rw [Complex.arg_I] at hArg
    refine hArg.congr' (hPos.mono fun η hη => ?_)
    simp only [affineLogArgument,Complex.log_im,affineSpectralPosition,id_eq,mul_zero,add_zero,g]
    exact Complex.arg_mul_real (inv_pos.mpr hη) _
  have hL : Tendsto (fun η => ∫ x, affineLogArgument id (fun _ => 0) 0 (w η) x ∂μ)
      atTop (𝓝 (∫ _ : ℝ, Real.pi/2 ∂μ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi)
      ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun y =>
        (measurable_affineLogArgument measurable_id measurable_const 0 (w y)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,affineLogArgument,Complex.log_im]
        exact Complex.abs_arg_le_pi _
    · exact ae_of_all _ hPoint
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hL
  have hQuad := Complex.continuous_im.continuousAt.tendsto.comp
    (((hm.pow 2).const_mul (t : ℂ)).div_const (2 : ℂ))
  have hQ : Tendsto (fun y => ((t : ℂ)*m y^2/2).im) atTop (𝓝 0) := by
    simp only [Function.comp_def,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_div,Complex.zero_im] at hQuad
    exact hQuad
  have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hResult := hOne.sub ((hL.add hQ).div_const Real.pi)
  have hHalf : 1-((Real.pi/2+0)/Real.pi) = (1/2 : ℝ) := by field_simp [Real.pi_ne_zero]; ring
  rw [hHalf] at hResult
  exact hResult.congr' (Eventually.of_forall fun _ => rfl)

/-- The height derivative of the logarithmic cumulative is the real part
of the physical transform divided by π. -/
theorem hasDerivAt_verticalFreeSpectralMeasureCDF (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (verticalFreeSpectralMeasureCDF μ t E)
      ((freeSpectralMeasureStieltjes μ t ((E : ℂ)+(η : ℂ)*Complex.I)).re/Real.pi) η := by
  let z := fun u : ℝ => (E : ℂ)+(u : ℂ)*Complex.I
  let m := fun u : ℝ => freeSpectralMeasureStieltjes μ t (z u)
  let J := Ioi (0 : ℝ)
  have hz (u : ℝ) : (z u).im = u := by simp [z,Complex.mul_im]
  have hZ₀ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt η (hasDerivAt_id η)
  have hZ : HasDerivAt z Complex.I η := by
    simpa only [z,Function.comp_def,id_eq,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul]
      using (hZ₀.mul_const Complex.I).const_add (E : ℂ)
  have hV (u : ℝ) (hu : 0 < u) : 0 < (z u).im := by simpa only [hz] using hu
  have hZero (u : ℝ) : affineSpectralPosition id (fun _ : ℝ => 0) u = id := by
    funext x
    simp only [affineSpectralPosition,id_eq,mul_zero,add_zero]
  have hC : ContinuousAt m η := (continuousAt_freeSpectralMeasureStieltjes μ ht (hV η hη)).comp hZ.continuousAt
  have hFix (u : ℝ) (hu : u ∈ J) : m u = spectralMeasureStieltjes
      (μ.map (affineSpectralPosition id (fun _ : ℝ => 0) u)) (z u+(t : ℂ)*m u) := by
    rw [hZero,Measure.map_id]
    exact (freeSpectralMeasureStieltjes_spec μ ht (hV u hu)).2.symm
  have hPos : 0 < (z η+(t : ℂ)*m η).im := by
    simp only [Complex.add_im,Complex.im_ofReal_mul,hz]
    exact add_pos_of_pos_of_nonneg hη
      (mul_nonneg ht (freeSpectralMeasureStieltjes_spec μ ht (hV η hη)).1.le)
  change HasDerivAt (fun u => verticalFreeSpectralMeasureCDF μ t E u) ((m η).re/Real.pi) η
  rcases eq_or_lt_of_le ht with hTime | hTime
  · have hP := hasDerivWithinAt_integral_affineLogArgument μ (base := id) (speed := fun _ : ℝ => 0)
      measurable_id measurable_const (D := 0) (ae_of_all _ fun _ => by simp)
      (hV η hη) (hZ.hasDerivWithinAt (s := J))
    have hI : (∫ x, (((0 : ℂ)-Complex.I)*spectralCauchyKernel (z η) x).im ∂μ) = -(m η).re := by
      have h := integral_im ((integrable_spectralCauchyKernel μ (hV η hη)).const_mul ((0 : ℂ)-Complex.I))
      rw [integral_const_mul] at h
      change (∫ x, (((0 : ℂ)-Complex.I)*spectralCauchyKernel (z η) x).im ∂μ) =
        (((0 : ℂ)-Complex.I)*spectralMeasureStieltjes μ (z η)).im at h
      rw [h,show m η = spectralMeasureStieltjes μ (z η) by
        simp only [m,← hTime,freeSpectralMeasureStieltjes_zero μ (hV η hη)]]
      simp [Complex.mul_im]
    simp only [affineSpectralKernel,hZero,id_eq,Complex.ofReal_zero] at hP
    rw [hI] at hP
    have hD := ((hP.div_const Real.pi).const_sub (1 : ℝ)).hasDerivAt (Ioi_mem_nhds hη)
    simpa only [verticalFreeSpectralMeasureCDF,spectralMeasureFreeCDFAt,affineFreeCDFAt,← hTime,
      affineLogArgument,Complex.ofReal_zero,zero_mul,add_zero,zero_div,Complex.zero_im,neg_div,neg_neg,z,m,hZero,id_eq]
      using hD
  · have hP := hasDerivWithinAt_affineFreeCDFAt μ (base := id) (speed := fun _ : ℝ => 0)
      measurable_id measurable_const (D := 0) (ae_of_all _ fun _ => by simp)
      (show η ∈ J from hη) hZ.hasDerivWithinAt hC.continuousWithinAt hTime (hV η hη).le hPos hFix
    have hD := hP.hasDerivAt (Ioi_mem_nhds hη)
    simpa only [verticalFreeSpectralMeasureCDF,spectralMeasureFreeCDFAt,affineFreeCDFAt,
      affineLogArgument,hZero,id_eq,Complex.ofReal_zero,zero_mul,integral_zero,sub_zero,Complex.mul_im,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,z,m] using hD

end LevyProbe
