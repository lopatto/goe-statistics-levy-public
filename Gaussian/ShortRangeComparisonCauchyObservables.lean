module

public import Gaussian.ShortRangeComparisonCauchyProfile
public import Mathlib.Probability.Process.Filtration

/-! The adapted and continuous coefficients of the actual cutoff comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 700000

open Set MeasureTheory
open scoped BigOperators NNReal

namespace LevyProbe

variable {Ω : Type*} {n : ℕ} {start last : ℝ}

/-- The actual amplitude, moving particle and PDE profile of the cutoff comparison. -/
def shortRangeKernelCauchyComparisonPaths
    (path : Ω → ShortRangeParticlePath n start last) (position r : ℝ → Ω → Fin n → ℝ)
    (left right radius : ℕ) (rateScale amplitude : ℝ) (source : Fin n) (origin mesh : ℝ)
    (density cutoff : ℝ≥0) (s₀ s₁ : ℝ) : ShortRangeComparisonPaths Ω (Fin n) :=
  shortRangeComparisonKernelPaths path position r
    (shortRangeKernelCauchyComparisonProfile path left right radius rateScale amplitude source origin mesh
      density cutoff s₀ s₁) left right radius rateScale amplitude source

/-- Global joint Borel coefficients for the actual normalized energy drift. -/
theorem measurable_shortRangeKernelCauchyComparisonPaths_observables [MeasurableSpace Ω]
    (path : Ω → ShortRangeParticlePath n start last) (hPath : Measurable path)
    (position r : ℝ → Ω → Fin n → ℝ)
    (hPosition : ∀ i, Measurable (fun q : ℝ × Ω => position q.1 q.2 i))
    (hParticleDrift : ∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i))
    (left right radius : ℕ) (rateScale amplitude : ℝ) (source : Fin n) (origin mesh : ℝ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ : ℝ} (h₀ : 0 < s₀) (s₁ scale σ : ℝ) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right radius rateScale amplitude
      source origin mesh density cutoff s₀ s₁
    (∀ t, Measurable (p.diff t)) ∧
      (∀ i, Measurable (fun q : ℝ × Ω => p.amplitudeDrift q.1 q.2 i)) ∧
      Measurable (fun q : ℝ × Ω => p.drift scale σ q.1 q.2) := by
  intro p
  let w := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source
  let weights (ω : Ω) (i : Fin n) := mesh*w s₁ ω i
  let F := truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh) weights density cutoff s₀ s₀ s₁
  have hW (i : Fin n) := measurable_shortRangeComparisonKernelWeight path hPath left right radius rateScale amplitude source i
  have hWeights (i : Fin n) : Measurable (fun ω => weights ω i) :=
    ((hW i).comp (measurable_const.prodMk measurable_id)).const_mul mesh
  have hF (m k : ℕ) (i : Fin n) : Measurable (fun q : ℝ × Ω => F m k q.1 q.2 (position q.1 q.2 i)) :=
    measurable_shortRangeComparisonProfile_eval (F m k)
      (measurable_truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh) weights
        (fun j _ => hWeights j) hDensity hCutoff h₀ m k) (fun t ω => position t ω i) (hPosition i)
  have hDiff (i : Fin n) : Measurable (fun q : ℝ × Ω => p.diff q.1 q.2 i) := (hW i).sub (hF 0 0 i)
  have hAmplitude (i : Fin n) : Measurable (fun q : ℝ × Ω => p.amplitudeDrift q.1 q.2 i) :=
    measurable_shortRangeComparisonKernelAmplitudeDrift path hPath position r _ hPosition left right radius rateScale amplitude source i
  refine ⟨fun t => measurable_pi_iff.mpr (fun i => (hDiff i).comp (measurable_const.prodMk measurable_id)),hAmplitude,?_⟩
  exact p.measurable_drift hDiff (hF 1 0) (hF 0 1) (hF 0 2) hAmplitude hParticleDrift

/-- On a compact collision-free path the actual profile's sampled energy,
amplitude drift, and total comparison drift are continuous. -/
theorem continuousOn_shortRangeKernelCauchyComparisonPaths_observables
    (path : Ω → ShortRangeParticlePath n start last) (position r : ℝ → Ω → Fin n → ℝ)
    (left right radius : ℕ) {rateScale : ℝ} (hRate : 0 ≤ rateScale) (amplitude : ℝ) (source : Fin n)
    (origin mesh : ℝ) {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ : ℝ} (h₀ : 0 < s₀) (hs₁ : s₁ ∈ Icc start last) (scale σ : ℝ) {ω : Ω}
    (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n start last)
    (hPosition : ∀ t : Icc start last, position t.val ω = path ω t)
    (hParticleDrift : ∀ i, ContinuousOn (fun t => r t ω i) (Icc s₁ last)) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right radius rateScale amplitude
      source origin mesh density cutoff s₀ s₁
    (∀ i, ContinuousOn (fun t => p.diff t ω i) (Icc s₁ last)) ∧
      (∀ i, ContinuousOn (fun t => p.amplitudeDrift t ω i) (Icc s₁ last)) ∧
      ContinuousOn (fun t => p.drift scale σ t ω) (Icc s₁ last) := by
  intro p
  let w := shortRangeComparisonKernelWeight path left right radius rateScale amplitude source
  let weights (ψ : Ω) (i : Fin n) := mesh*w s₁ ψ i
  let F := truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh) weights density cutoff s₀ s₀ s₁
  have hSub : Icc s₁ last ⊆ Icc start last := Icc_subset_Icc_left hs₁.1
  have hZ (i : Fin n) : ContinuousOn (fun t => position t ω i) (Icc s₁ last) := by
    apply ContinuousOn.mono _ hSub
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_apply i).comp (path ω).continuous).congr fun t => by
      change path ω t i = position t.val ω i
      rw [hPosition t]
  have hF (m k : ℕ) (i : Fin n) : ContinuousOn (fun t => F m k t ω (position t ω i)) (Icc s₁ last) :=
    continuousOn_shortRangeComparisonProfile_eval (fun t x => F m k t ω x)
      (continuous_truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh)
        weights hDensity hCutoff h₀ m k ω).continuousOn (fun t => position t ω i) (hZ i)
  have hW := shortRangeComparisonKernelWeight_solution path position left right radius hRate amplitude source
    (hs₁.1.trans hs₁.2) hDistinct hPosition
  have hWC (i : Fin n) : ContinuousOn (fun t => w t ω i) (Icc s₁ last) :=
    ((continuous_apply i).comp_continuousOn hW.continuousOn).mono hSub
  have hDiff (i : Fin n) : ContinuousOn (fun t => p.diff t ω i) (Icc s₁ last) := (hWC i).sub (hF 0 0 i)
  have hAmplitude (i : Fin n) : ContinuousOn (fun t => p.amplitudeDrift t ω i) (Icc s₁ last) :=
    (hW.continuousOn_generator (continuousOn_shortRangeComparisonKernelRate path position left right radius rateScale
      hDistinct hPosition) i).mono hSub
  exact ⟨hDiff,hAmplitude,p.continuousOn_drift scale σ ω hDiff (hF 1 0) (hF 0 1) (hF 0 2) hAmplitude hParticleDrift⟩

/-- The Brownian coefficients depend only on the current positions and
the kernel observations at the current and earlier smoothing-start dates. -/
theorem measurable_shortRangeKernelCauchyComparisonPaths_adapted {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right radius : ℕ) (rateScale amplitude : ℝ)
    (source : Fin n) (origin mesh : ℝ) {density cutoff : ℝ≥0}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) {s₀ : ℝ} (h₀ : 0 < s₀) {s₁ t : ℝ≥0}
    (hst : s₁ ≤ t) (hPosition : Measurable[ℱ t] (position t))
    (hEarlier : Measurable[ℱ s₁] (shortRangeComparisonKernelWeight path left right radius rateScale amplitude source s₁))
    (hNow : Measurable[ℱ t] (shortRangeComparisonKernelWeight path left right radius rateScale amplitude source t)) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right radius rateScale amplitude
      source origin mesh density cutoff s₀ s₁
    Measurable[ℱ t] (p.diff t) ∧ Measurable[ℱ t] (p.grad t) ∧ Measurable[ℱ t] (p.hess t) := by
  intro p
  let _ : MeasurableSpace Ω := ℱ t
  let weights (ω : Ω) (i : Fin n) := mesh*shortRangeComparisonKernelWeight path left right radius rateScale amplitude
    source s₁ ω i
  let F := truncatedCauchyComparisonMixedPartial Finset.univ (flatParticleGrid origin mesh) weights density cutoff s₀ s₀ s₁
  let age : ℝ := max (s₀/2) ((t:ℝ)-s₁+s₀)
  have hAge : 0 < age := (half_pos h₀).trans_le (le_max_left _ _)
  have hWeights (i : Fin n) : Measurable (fun ω => weights ω i) :=
    ((measurable_pi_apply i).comp (hEarlier.mono (ℱ.mono hst) le_rfl)).const_mul mesh
  have hPos (i : Fin n) : Measurable (fun ω => position t ω i) :=
    (measurable_pi_apply i).comp hPosition
  have hKernel (m k : ℕ) (j : Fin n) : Measurable
      (fun x => truncatedCauchyMixedPartial density cutoff m k age (x-flatParticleGrid origin mesh j)) := by
    apply Continuous.measurable
    rw [← continuousOn_univ]
    exact (continuousOn_truncatedCauchyMixedPartial hDensity hCutoff m k).comp
      (continuous_const.prodMk (continuous_id.sub continuous_const)).continuousOn (fun _ _ => hAge)
  have hF (m k : ℕ) (i : Fin n) : Measurable (fun ω => F m k t ω (position t ω i)) := by
    unfold F truncatedCauchyComparisonMixedPartial truncatedCauchyFiniteSmoothingMixedPartial
    exact Finset.measurable_sum _ fun j _ => (hWeights j).mul ((hKernel m k j).comp (hPos i))
  change Measurable[ℱ t] (fun ω i => shortRangeComparisonKernelWeight path left right radius rateScale amplitude
      source t ω i-F 0 0 t ω (position t ω i)) ∧
    Measurable[ℱ t] (fun ω i => F 0 1 t ω (position t ω i)) ∧
    Measurable[ℱ t] (fun ω i => F 0 2 t ω (position t ω i))
  have hD (i : Fin n) : Measurable (fun ω => shortRangeComparisonKernelWeight path left right radius rateScale amplitude
      source t ω i-F 0 0 t ω (position t ω i)) :=
    ((measurable_pi_apply i).comp hNow).sub (hF 0 0 i)
  exact ⟨measurable_pi_iff.mpr hD,measurable_pi_iff.mpr (hF 0 1),measurable_pi_iff.mpr (hF 0 2)⟩

end LevyProbe
