module

public import Gaussian.DeformedShiftMinorPhase
public import Gaussian.DeformedShiftDeletionContourL2
public import Gaussian.DeformedShiftPhaseTaylorGoodEvent

/-! The actual diagonal-resolvent phase difference has its exact leading
minor-phase linear term, controlled by the deleted-statistic second moment. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The source T2 Taylor estimate under the sharp centered diagonal bound
on a measured good event and the universal resolvent bound everywhere. -/
theorem norm_integral_centeredDiagonal_phase_sub_linear_le_of_good
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (i : Fin n) (s E : ℝ) {η : ℝ} (hη : 0 < η)
    {S : Set (UpperEntries n)} (hS : MeasurableSet S)
    {L : ℝ} (hL : 0 ≤ L)
    (hGood : ∀ w ∈ S,
      ‖diagonalResolvent w i E η-(∫ v, diagonalResolvent v i E η ∂μ)‖ ≤ L) :
    let Z (w : UpperEntries n) := diagonalResolvent w i E η-
      (∫ v, diagonalResolvent v i E η ∂μ)
    let Δ := deformedShiftDeletionStatistic μ f i
    let W := shiftSpectralPhase μ f s
    let P := deformedShiftMinorPhase μ f i s
    ‖(∫ w, Z w*(W w-P w) ∂μ)-
      (s : ℂ)*Complex.I*(∫ w, Z w*(Δ w : ℂ)*P w ∂μ)‖ ≤
      s^2*(L*(∫ w, (Δ w)^2 ∂μ)+(2/η)*(4*(n : ℝ)*B)^2*μ.real Sᶜ) := by
  intro Z Δ W P
  let p (w : UpperEntries n) := zeroSites w {i}
  let X := centeredShiftSpectralStatistic μ f
  let Y (w : UpperEntries n) := centeredShiftSpectralStatistic (μ.map p) f (p w)
  let M (w : UpperEntries n) := diagonalResolvent w i E η
  have hp : Measurable p := measurable_zeroSites {i}
  let _ : IsProbabilityMeasure (μ.map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have hX : Measurable X := (measurable_shiftSpectralStatistic hf).sub_const _
  have hY : Measurable Y := ((measurable_shiftSpectralStatistic hf).sub_const _).comp hp
  have hD (w : UpperEntries n) : |X w-Y w| ≤ 4*(n : ℝ)*B :=
    (abs_sub _ _).trans ((add_le_add
      (abs_centeredShiftSpectralStatistic_le_of_bounded (μ := μ) hB w)
      (abs_centeredShiftSpectralStatistic_le_of_bounded (μ := μ.map p) hB (p w))).trans_eq (by ring))
  have hCap (w : UpperEntries n) : ‖M w‖ ≤ η⁻¹ :=
    norm_resolventEntry_le_inv_height w i i E hη
  have hMeas : Measurable M :=
    (continuous_resolventEntry i i E η hη.ne').measurable
  have hM : Integrable M μ :=
    (integrable_const (η⁻¹ : ℝ)).mono' hMeas.aestronglyMeasurable (ae_of_all _ hCap)
  have hMean : ‖∫ w, M w ∂μ‖ ≤ η⁻¹ := by
    refine (norm_integral_le_of_norm_le (integrable_const (η⁻¹ : ℝ)) (ae_of_all _ hCap)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  have hZ : Integrable Z μ := hM.sub (integrable_const _)
  have hGlobal (w : UpperEntries n) : ‖Z w‖ ≤ 2/η :=
    (norm_sub_le _ _).trans ((add_le_add (hCap w) hMean).trans_eq (by ring))
  exact norm_integral_weighted_phase_sub_linear_le_of_good_event hZ hX hY hD s hS hL hGood hGlobal

end LevyProbe
