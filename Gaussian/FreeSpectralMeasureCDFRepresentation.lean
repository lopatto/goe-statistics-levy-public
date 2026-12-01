module

public import Gaussian.FreeSpectralMeasureCDFVertical
public import Gaussian.FreeSpectralMeasureNoAtoms
public import Gaussian.SpectralMeasureCDFTimeZero
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The logarithmic primitive is the actual probability CDF in the physical bulk. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- Equality of the positive-height transforms identifies the logarithmic
primitive at every positive height, since their height derivatives and
normalizations agree. -/
theorem verticalFreeSpectralMeasureCDF_eq_of_freeSpectralMeasureStieltjes_eq
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 ≤ t)
    (hRep : ∀ z : ℂ, 0 < z.im → freeSpectralMeasureStieltjes μ t z = spectralMeasureStieltjes ν z)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    verticalFreeSpectralMeasureCDF μ t E η = verticalFreeSpectralMeasureCDF ν 0 E η := by
  let f := verticalFreeSpectralMeasureCDF μ t E-verticalFreeSpectralMeasureCDF ν 0 E
  have hD (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt f 0 x := by
    let z := (E : ℂ)+(x : ℂ)*Complex.I
    have hz : 0 < z.im := by simpa only [z,Complex.add_im,Complex.ofReal_im,
      Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add] using (mem_Ioi.mp hx)
    have h₁ := hasDerivAt_verticalFreeSpectralMeasureCDF μ ht E hx
    have h₂ := hasDerivAt_verticalFreeSpectralMeasureCDF ν le_rfl E hx
    change HasDerivAt (verticalFreeSpectralMeasureCDF ν 0 E) ((freeSpectralMeasureStieltjes ν 0 z).re/Real.pi) x at h₂
    rw [freeSpectralMeasureStieltjes_zero ν hz,← hRep z hz] at h₂
    have hM : HasDerivAt (verticalFreeSpectralMeasureCDF μ t E) ((freeSpectralMeasureStieltjes μ t z).re/Real.pi) x := h₁
    simpa only [f,sub_self] using hM.sub h₂
  have hSame (x : ℝ) (hx : 0 < x) : f x = f η := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hD y hy).hasDerivWithinAt) (fun _ _ => norm_zero.le) (convex_Ioi (0 : ℝ)) hη hx
    have h0 : ‖f x-f η‖ ≤ 0 := by simpa only [zero_mul] using h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hL : Tendsto f atTop (𝓝 0) := by
    have hEq : f = (fun x => verticalFreeSpectralMeasureCDF μ t E x-verticalFreeSpectralMeasureCDF ν 0 E x) := by
      funext x
      simp only [f,Pi.sub_apply]
    rw [hEq]
    simpa only [sub_self] using (tendsto_verticalFreeSpectralMeasureCDF_atTop μ ht E).sub
      (tendsto_verticalFreeSpectralMeasureCDF_atTop ν le_rfl E)
  have hK : Tendsto f atTop (𝓝 (f η)) := tendsto_const_nhds.congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => (hSame x hx).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hK hL)

/-- At a non-atomic starting energy the ordinary Poisson cumulative tends
to the exact closed left mass of a probability law. -/
theorem tendsto_verticalFreeSpectralMeasureCDF_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (E : ℝ) (hNoAtom : ν {E} = 0) :
    Tendsto (verticalFreeSpectralMeasureCDF ν 0 E) (𝓝[>] (0 : ℝ)) (𝓝 (ν.real (Iic E))) := by
  let z := fun η : ℝ => (E : ℂ)+(η : ℂ)*Complex.I
  have hZ : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 (E : ℂ)) := by
    have hC : Continuous z := by unfold z; fun_prop
    have hZ₀ : z 0 = (E : ℂ) := by simp [z]
    rw [← hZ₀]
    exact (hC.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  have hPos : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < (z η).im := by
    have hMembers : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    filter_upwards [hMembers] with η hη
    simpa only [z,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add] using (mem_Ioi.mp hη)
  have hNo : ∀ᵐ x ∂ν, affineSpectralPosition id (fun _ : ℝ => 0) (0 : ℝ) x ≠ E := by
    simp only [affineSpectralPosition,id_eq,mul_zero,add_zero,ae_iff,not_not]
    exact hNoAtom
  have hL := tendsto_integral_affineLogArgument_at_real ν measurable_id measurable_const
    (a := fun _ => 0) tendsto_const_nhds hZ hPos hNo
  have hD := (hL.div_const Real.pi).const_sub 1
  have hRef : 1-(∫ x, affineLogArgument id (fun _ : ℝ => 0) 0 (E : ℂ) x ∂ν)/Real.pi =
      ν.real (Iic E) := by
    simpa only [spectralMeasureFreeCDFAt,affineFreeCDFAt,Complex.ofReal_zero,zero_mul,add_zero,
      zero_div,Complex.zero_im] using spectralMeasureFreeCDFAt_zero_real_eq_measureReal_Iic ν E 0
  rw [hRef] at hD
  refine hD.congr' (Eventually.of_forall fun η => ?_)
  simp only [verticalFreeSpectralMeasureCDF,spectralMeasureFreeCDFAt,affineFreeCDFAt,z,
    Complex.ofReal_zero,zero_mul,add_zero,zero_div,Complex.zero_im]

/-- A positive internal height at the real boundary identifies the exact
logarithmic cumulative with the true free probability left mass. -/
theorem spectralMeasureFreeCDFAt_eq_measureReal_Iic_of_boundary
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t)
    (hRep : ∀ z : ℂ, 0 < z.im → freeSpectralMeasureStieltjes μ t z = spectralMeasureStieltjes ν z)
    {E : ℝ} {m₀ : ℂ} (hHeight : 0 < ((E : ℂ)+(t : ℂ)*m₀).im)
    (hApproach : Tendsto (fun η : ℝ => freeSpectralMeasureStieltjes μ t ((E : ℂ)+(η : ℂ)*Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 m₀)) :
    spectralMeasureFreeCDFAt μ t (E : ℂ) m₀ = ν.real (Iic E) := by
  let z := fun η : ℝ => (E : ℂ)+(η : ℂ)*Complex.I
  let m := fun η : ℝ => freeSpectralMeasureStieltjes μ t (z η)
  let w := fun η : ℝ => z η+(t : ℂ)*m η
  let w₀ := (E : ℂ)+(t : ℂ)*m₀
  let l := 𝓝[>] (0 : ℝ)
  have hZ : Tendsto z l (𝓝 (E : ℂ)) := by
    have hC : Continuous z := by unfold z; fun_prop
    have hZ₀ : z 0 = (E : ℂ) := by simp [z]
    rw [← hZ₀]
    exact (hC.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  have hW : Tendsto w l (𝓝 w₀) := hZ.add (hApproach.const_mul (t : ℂ))
  have hLog : Tendsto (fun η => ∫ x, affineLogArgument id (fun _ => 0) 0 (w η) x ∂μ)
      l (𝓝 (∫ x, affineLogArgument id (fun _ => 0) 0 w₀ x ∂μ)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi)
      ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun y =>
        (measurable_affineLogArgument measurable_id measurable_const 0 (w y)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,affineLogArgument,Complex.log_im]
        exact Complex.abs_arg_le_pi _
    · apply ae_of_all
      intro x
      have hSlit : w₀-(x : ℂ) ∈ Complex.slitPlane := Or.inr (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hHeight.ne')
      have hL := (Complex.continuousAt_arg hSlit).tendsto.comp (hW.sub_const (x : ℂ))
      simpa only [Function.comp_def,affineLogArgument,Complex.log_im,affineSpectralPosition,id_eq,
        zero_mul,add_zero] using hL
  have hQ : Tendsto (fun η => ((t : ℂ)*m η^2/2).im) l (𝓝 (((t : ℂ)*m₀^2/2).im)) := by
    have h := Complex.continuous_im.continuousAt.tendsto.comp
      (((hApproach.pow 2).const_mul (t : ℂ)).div_const (2 : ℂ))
    simpa only [Function.comp_def,m,z] using h
  have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hF : Tendsto (verticalFreeSpectralMeasureCDF μ t E) l (𝓝 (spectralMeasureFreeCDFAt μ t (E : ℂ) m₀)) :=
    hOne.sub ((hLog.add hQ).div_const Real.pi)
  let _ : NullSingletonClass ν := nullSingletonClass_of_freeSpectralMeasureStieltjes_eq μ ν ht hRep
  have hCDF := tendsto_verticalFreeSpectralMeasureCDF_zero ν E (measure_singleton E)
  have hV : Tendsto (verticalFreeSpectralMeasureCDF μ t E) l (𝓝 (ν.real (Iic E))) := by
    refine hCDF.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with η hη
    exact (verticalFreeSpectralMeasureCDF_eq_of_freeSpectralMeasureStieltjes_eq μ ν ht.le hRep E hη).symm
  exact tendsto_nhds_unique hF hV

/-- The genuine left mass of the positive-time free law has the physical
boundary density on every open energy interval of positive internal height. -/
theorem hasDerivAt_freeSpectralMeasureCDF_measureReal_Iic
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t)
    (hRep : ∀ z : ℂ, 0 < z.im → freeSpectralMeasureStieltjes μ t z = spectralMeasureStieltjes ν z)
    {J : Set ℝ} (hJ : IsOpen J) {E : ℝ} (hE : E ∈ J) {m : ℝ → ℂ} (hC : ContinuousOn m J)
    (hHeight : ∀ e ∈ J, 0 < ((e : ℂ)+(t : ℂ)*m e).im)
    (hFix : ∀ e ∈ J, m e = spectralMeasureStieltjes μ ((e : ℂ)+(t : ℂ)*m e))
    (hLimit : ∀ e ∈ J, Tendsto (fun η : ℝ => freeSpectralMeasureStieltjes μ t
      ((e : ℂ)+(η : ℂ)*Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (m e))) :
    HasDerivAt (fun e => ν.real (Iic e)) ((m E).im/Real.pi) E := by
  have hP := hasDerivAt_spectralMeasureFreeCDFAt_real μ hE (hJ.mem_nhds hE) ht
    (hC E hE) (hHeight E hE) hFix
  apply hP.congr_of_eventuallyEq
  filter_upwards [hJ.mem_nhds hE] with e he
  exact (spectralMeasureFreeCDFAt_eq_measureReal_Iic_of_boundary μ ν ht hRep
    (hHeight e he) (hLimit e he)).symm

end LevyProbe
