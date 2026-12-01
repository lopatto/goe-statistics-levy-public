module

public import Gaussian.ShortRangeComparisonKernelAmplitude
public import Gaussian.ShortRangeKernelPrefix
public import Gaussian.DysonPastAugmentation

/-! Predictability of the actual measurable scaled cutoff kernel along its prefix. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory

namespace LevyProbe

/-- A globally measurable version may replace an adapted observation on
a null set while retaining measurability in the same augmented past. -/
theorem measurable_dysonAugmentedPast_of_aeEq_augmented {Ω A : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] {P : Measure Ω} {m : MeasurableSpace Ω} {f g : Ω → A}
    (hf : Measurable[mΩ] f) (hg : Measurable[dysonAugmentedPast P m] g) (hEq : f =ᵐ[P] g) :
    Measurable[dysonAugmentedPast P m] f := by
  intro E hE
  obtain ⟨_,F,hF,hEqF⟩ := hg hE
  refine ⟨hf hE,F,hF,?_⟩
  filter_upwards [hEq,hEqF] with ω hω ho
  change (f ω ∈ E) ↔ ω ∈ F
  rw [hω]
  exact ho

/-- For each deterministic observation date, the selected scaled column
is an augmented-past observable whenever the prefix path is observed at
that date. Equality uses only the rates before observation. -/
theorem measurable_shortRangeComparisonKernelWeight_of_ae_prefix
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {m : MeasurableSpace Ω}
    {n : ℕ} {start last t : ℝ} (hStart : start ≤ t) (hEnd : t ≤ last)
    (path : Ω → ShortRangeParticlePath n start last) (hPath : Measurable[mΩ] path)
    (prefixPath : Ω → ShortRangeParticlePath n start t) (hPrefix : Measurable[dysonAugmentedPast P m] prefixPath)
    (hPaths : ∀ᵐ ω ∂P, path ω ∈ shortRangeDistinctParticlePaths n start last ∧
      prefixPath ω ∈ shortRangeDistinctParticlePaths n start t ∧
      ∀ u (hu : u ∈ Icc start t), path ω ⟨u,Icc_subset_Icc_right hEnd hu⟩ = prefixPath ω ⟨u,hu⟩)
    (left right radius : ℕ) {rateScale : ℝ} (hRate : 0 ≤ rateScale) (amplitude : ℝ) (source : Fin n) :
    Measurable[dysonAugmentedPast P m]
      (shortRangeComparisonKernelWeight path left right radius rateScale amplitude source t) := by
  let full := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source t
  let stopped := shortRangeComparisonKernelWeight prefixPath left right radius rateScale amplitude source t
  have hEval {b : ℝ} {m' : MeasurableSpace Ω} {x : Ω → ShortRangeParticlePath n start b}
      (hX : Measurable[m'] x) :
      Measurable[m'] (shortRangeComparisonKernelWeight x left right radius rateScale amplitude source t) := by
    let _ : MeasurableSpace Ω := m'
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_shortRangeComparisonKernelWeight x hX left right radius rateScale amplitude source i).comp
      (measurable_const.prodMk measurable_id)
  have hEq : full =ᵐ[P] stopped := by
    filter_upwards [hPaths] with ω hω
    funext i
    unfold full stopped shortRangeComparisonKernelWeight
    rw [shortRangeMeasurableParticleKernel_eq_of_prefix hEnd left right radius hRate (path ω) (prefixPath ω)
      hω.1 hω.2.1 ⟨le_rfl,hStart⟩ ⟨hStart,le_rfl⟩ hω.2.2 i source]
  exact measurable_dysonAugmentedPast_of_aeEq_augmented (hEval hPath) (hEval hPrefix) hEq

end LevyProbe
