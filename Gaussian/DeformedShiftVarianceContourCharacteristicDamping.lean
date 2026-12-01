module

public import Gaussian.DeformedShiftVarianceContourCharacteristicResidual
public import Gaussian.ShiftCharacteristicLaw

/-! The characteristic ODE applies directly to the centered native
compact spectral statistic with its exact deterministic variance. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

theorem norm_charFun_gaussianFrom_centeredGrowing_le_of_areaResidual
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    (time density cutoff : ℝ≥0) (r : ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 (deformedShiftGrowingRawHeatProfileTest time density cutoff r R))
    {L E F s : ℝ} (hL : 0 ≤ L) (hs : |s| ≤ F) :
    let μ := gaussianFrom u t
    let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
    let χ := scaledShiftCutoff R
    let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
    let V := deformedShiftVarianceContourVariance u t f χ (-(3*R)) (3*R) ε (2*R)
    L ≤ V →
    (∀ x : ℝ, |x| ≤ F → ‖deformedShiftCharacteristicAreaResidual u t f χ ε x‖ ≤ E) →
    ‖ψ s‖ ≤ Real.exp (-(L*s^2/2))+|s| *(E/(2*Real.pi)) := by
  intro μ f χ ψ V hLV hErr
  let Z := centeredShiftSpectralStatistic μ f
  let ν := μ.map Z
  let v : ℝ≥0 := ⟨V,hL.trans hLV⟩
  have hFm : Measurable Z := (measurable_shiftSpectralStatistic hf.continuous.measurable).sub_const _
  have hfs : HasCompactSupport f := (hasCompactSupport_scaledShiftCutoff hR).mul_right
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 inferInstance
  obtain ⟨C,hC⟩ := hfs.exists_bound_of_continuous hf.continuous
  have hI := integrable_shiftSpectralStatistic_of_bounded (μ:=μ) hf.continuous.measurable
    (fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have hZ : Integrable Z μ := hI.sub (integrable_const _)
  have hMoment : MemLp (id : ℝ → ℝ) 1 ν := memLp_one_iff_integrable.mpr
    ((integrable_map_measure measurable_id.aestronglyMeasurable hFm.aemeasurable).mpr hZ)
  have hBound (x : ℝ) (hx : x ∈ Icc (-F) F) :
      ‖deriv (charFun ν) x+((v:ℝ)*x) • charFun ν x‖ ≤ E/(2*Real.pi) :=
    norm_deriv_charFun_gaussianFrom_centeredGrowing_add_variance_le_of_areaResidual
      hn u ht time density cutoff r hR hε hf x (hErr x (abs_le.mpr hx))
  exact norm_charFun_le_of_gaussian_deriv_error hMoment v hLV hBound hs

end LevyProbe
