module

public import Gaussian.ShortRangePathDerivativeIntegral
public import Gaussian.ShortRangeLabelEndpointProbability

/-! The a.e. ordered label derivative has its common path norm envelope and exact path FTC. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval unitInterval NNReal

namespace LevyProbe

/-- A Lipschitz continued family supplies the polynomial envelope required to
integrate its actual safe-label derivative in the compact path space. -/
theorem shortRangeLabelBochnerFTC_of_safe_labels {n : ℕ} {T : ℝ}
    {Y : I → DysonWindowPath n T} {L : ℝ≥0} (hY : LipschitzWith L Y)
    {D : ℝ → DysonWindowPath n T} (hD : Measurable D)
    {S : Set I} (hFull : ∀ᵐ a : I, a ∈ S)
    (hDeriv : ∀ a ∈ S, a.val ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (fun b : ℝ => Y (projIcc 0 1 zero_le_one b)) (D a.val) a.val)
    (hFTC : ∀ t i, ∫ a in (0:ℝ)..1, D a t i = Y 1 t i-Y 0 t i) :
    (∀ᵐ a : I, ‖D a.val‖ ≤ L) ∧
    IntervalIntegrable D volume 0 1 ∧ (∫ a in (0:ℝ)..1, D a) = Y 1-Y 0 := by
  have hOpen : ∀ᵐ a : I, a.val ∈ Ioo (0:ℝ) 1 := by
    have h := ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,← unitInterval.measurePreserving_coe.map_eq] at h
    exact (ae_map_iff unitInterval.measurePreserving_coe.measurable.aemeasurable measurableSet_Ioo).1 h
  have hSub : ∀ᵐ a : I, ‖D a.val‖ ≤ L := by
    filter_upwards [hOpen,hFull] with a ha hGood
    exact norm_shortRangeLabelDerivative_le_of_lipschitz hY ha (hDeriv a hGood ha)
  have hBound : ∀ᵐ a : ℝ ∂volume.restrict (uIoc (0:ℝ) 1), ‖D a‖ ≤ L := by
    rw [uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1),Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← unitInterval.measurePreserving_coe.map_eq]
    have hMeasure : MeasurableSet {a : ℝ | ‖D a‖ ≤ (L:ℝ)} := measurableSet_le hD.norm measurable_const
    exact (ae_map_iff unitInterval.measurePreserving_coe.measurable.aemeasurable hMeasure).2 hSub
  exact ⟨hSub,intervalIntegral_shortRangePathDerivative_eq hD hBound hFTC⟩

end LevyProbe
