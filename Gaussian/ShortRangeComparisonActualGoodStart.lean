module

public import Gaussian.ShortRangeComparisonInitialMean
public import Gaussian.ShortRangeComparisonStartMeasure
public import Gaussian.ShortRangeComparisonVariableStart
import Mathlib.Tactic.Positivity

/-! Selecting the auxiliary smoothing start for the actual comparison paths.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

private theorem measure_good_no_shortRangeComparisonStart_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {a d : ℝ} (had : a < d) (Q R : ℝ → Ω → ℝ)
    (hR : Measurable (fun q : ℝ × Ω => R q.1 q.2))
    (good : Set Ω) (hGoodMeas : MeasurableSet good) {ε₀ ε : ℝ≥0∞} (hGood : P goodᶜ ≤ ε₀)
    {M : ℝ} (hM : 0 < M) (noiseBound : ℝ)
    (hQInt : ∀ ω ∈ good, IntervalIntegrable (fun s => Q s ω) volume a d)
    (hQNonneg : ∀ ω ∈ good, ∀ s ∈ Icc a d, 0 ≤ Q s ω)
    (hMean : ∀ ω ∈ good, (∫ s in a..d, Q s ω) / (d - a) ≤ M)
    (hSection : ∀ s ∈ Icc a d, P (good ∩ {ω | noiseBound < |R s ω|}) ≤ ε) :
    P (good ∩ {ω | ¬∃ s ∈ Icc a d, Q s ω ≤ 2 * M ∧ |R s ω| ≤ noiseBound}) ≤ ε₀ + ε / 2⁻¹ := by
  let ν := shortRangeComparisonStartMeasure a d
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_shortRangeComparisonStartMeasure had
  let bad : Set (Icc a d × Ω) := {q | q.2 ∈ good ∧ noiseBound < |R q.1.val q.2|}
  have hRC : Measurable (fun q : Icc a d × Ω => R q.1.val q.2) :=
    hR.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hBad : MeasurableSet bad := (measurable_snd hGoodMeas).inter
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hRC))
  have h := measure_no_shortRange_goodStart_le ν P (fun q => Q q.1.val q.2) bad hBad good hGood hM
    (fun ω hω => integrable_shortRangeComparisonStartMeasure had (hQInt ω hω))
    (fun ω hω s => hQNonneg ω hω s.val s.property)
    (fun ω hω => (integral_shortRangeComparisonStartMeasure had (fun s => Q s ω)).trans_le (hMean ω hω))
    (fun s => hSection s.val s.property)
  refine (measure_mono ?_).trans h
  intro ω hω hExists
  obtain ⟨s,hs,hQ'⟩ := hExists
  exact hω.2 ⟨s.val,s.property,hQ',le_of_not_gt (fun hR' => hs ⟨hω.1,hR'⟩)⟩

/-- `universalityperturbation2`: given conditional remainder bounds for
each fixed smoothing start, a common sample event admits a start with
both a small initial norm and a good energy remainder. This gives the
precise selection used to pass from (3.174) to (3.175). -/
theorem measure_good_no_shortRangeKernelCauchyComparisonStart_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last) (hPath : Measurable path)
    (position r : ℝ → Ω → Fin n → ℝ)
    (hPosition : ∀ i, Measurable (fun q : ℝ × Ω => position q.1 q.2 i))
    (hParticle : ∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i))
    (left right radius : ℕ) {scale : ℝ} (hScale : 0 ≤ scale) (amplitude σ : ℝ)
    (source : Fin n) (origin mesh : ℝ) {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ a d b : ℝ} (h₀ : 0 < s₀) (ha : start ≤ a) (had : a < d) (hd : d ≤ last)
    (good : Set Ω) (hGoodMeas : MeasurableSet good) {ε₀ ε : ℝ≥0∞} (hGood : P goodᶜ ≤ ε₀)
    (hDistinct : ∀ ω ∈ good, path ω ∈ shortRangeDistinctParticlePaths n start last)
    (hPositionPath : ∀ ω ∈ good, ∀ t : Icc start last, position t.val ω = path ω t)
    {M : ℝ} (hM : 0 < M) (noiseBound : ℝ) :
    let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source
      origin mesh density cutoff s₀ s
    let Q (s : ℝ) (ω : Ω) := scale * (∑ i, ((p s).diff s ω i)^2)
    let R (s : ℝ) (ω : Ω) := shortRangeComparisonEnergyRemainder scale s (p s).diff ((p s).drift scale σ) ω b
    (∀ ω ∈ good, (∫ s in a..d, Q s ω) / (d - a) ≤ M) →
    (∀ s ∈ Icc a d, P (good ∩ {ω | noiseBound < |R s ω|}) ≤ ε) →
    P (good ∩ {ω | ¬∃ s ∈ Icc a d, Q s ω ≤ 2 * M ∧ |R s ω| ≤ noiseBound}) ≤ ε₀ + ε / 2⁻¹ := by
  intro p Q R hMean hSection
  have hR : Measurable (fun q : ℝ × Ω => R q.1 q.2) :=
    measurable_shortRangeKernelCauchyComparisonRemainder_variableStart path hPath position r hPosition hParticle
      left right radius scale amplitude σ source origin mesh hDensity hCutoff h₀ b
  have hQ (ω : Ω) (hω : ω ∈ good) : IntervalIntegrable (fun s => Q s ω) volume a d := by
    have hCont := continuousOn_shortRangeKernelCauchyComparisonPaths_initial_energy path position r left right radius
      (amplitude := amplitude) hScale source origin mesh hDensity hCutoff h₀ (ha.trans (had.le.trans hd)) ω (hDistinct ω hω) (hPositionPath ω hω)
    exact ((hCont.mono (Icc_subset_Icc ha hd)).const_mul scale).intervalIntegrable_of_Icc had.le
  exact measure_good_no_shortRangeComparisonStart_le P had Q R hR good hGoodMeas hGood hM noiseBound hQ
    (fun _ _ _ _ => mul_nonneg hScale (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hMean hSection

end LevyProbe
