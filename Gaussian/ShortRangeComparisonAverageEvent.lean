module

public import Gaussian.ShortRangeComparisonActualGoodStart
public import Gaussian.ShortRangeComparisonActualAverage
public import Gaussian.ShortRangeComparisonActualDissipation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Long-window cutoff comparison on a common overwhelming sample event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1100000

open Set MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- `universalityperturbation2`: integrate the fixed-start comparison
drift, choose a jointly good auxiliary start, and compare the actual
observed cutoff-kernel entry in squared time average. All initial,
mass, profile and stochastic errors use the same normalized path. -/
theorem measure_good_shortRangeKernelCauchyComparison_sq_average_gt_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last) (hPath : Measurable path)
    (position r : ℝ → Ω → Fin n → ℝ)
    (hPosition : ∀ i, Measurable (fun q : ℝ × Ω => position q.1 q.2 i))
    (hParticle : ∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i))
    (left right cutoffRadius : ℕ) {scale amplitude : ℝ} (hScale : 0 < scale) (hNormalize : scale * amplitude = 1)
    (σ : ℝ) (center source : Fin n) {radius : ℕ} (hWidth : 2 * radius ≤ cutoffRadius)
    (hLeft : radius ≤ center.val) (hRight : center.val + radius < n)
    (origin : ℝ) {mesh δ : ℝ} (hMesh : 0 < mesh) (hδ : 0 ≤ δ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ first second a b : ℝ} (h₀ : 0 < s₀) (hFirst : 0 < first) (hStart : first < second)
    (hSecond : second ≤ a) (hab : a < b) (hb : b ≤ last)
    (good : Set Ω) (hGoodMeas : MeasurableSet good) {ε₀ ε : ℝ≥0∞} (hGood : P goodᶜ ≤ ε₀)
    (hDistinct : ∀ ω ∈ good, path ω ∈ shortRangeDistinctParticlePaths n 0 last)
    (hPositionPath : ∀ ω ∈ good, ∀ t : Icc (0 : ℝ) last, position t.val ω = path ω t)
    (hParticleCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => r t ω i) (Icc first last))
    (hOrder : ∀ ω ∈ good, ∀ t ∈ Icc a b, StrictMono (position t ω))
    (hRigid : ∀ ω ∈ good, ∀ t ∈ Icc a b, ∀ i ∈ shortRangeIndexBlock center radius,
      |position t ω i - flatParticleGrid origin mesh i| ≤ δ)
    {width C exterior mean noiseBound massError approximation : ℝ}
    (hδwidth : 0 ≤ width) (hC : 0 ≤ C) (hExt : 0 ≤ exterior) (hMean₀ : 0 < mean)
    (hMass₀ : 0 ≤ massError) (hApprox₀ : 0 ≤ approximation) :
    let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position r left right cutoffRadius scale amplitude
      source origin mesh density cutoff s₀ s
    let U (ω : Ω) := shortRangeRatePathKernel (shortRangeParticleRatePath left right cutoffRadius scale (path ω))
    let rate (t : ℝ) (ω : Ω) := shortRangeIndexRate left right cutoffRadius scale (position t ω)
    let ζ (t : ℝ) := mesh * truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff
      (flatParticleGrid origin mesh center - flatParticleGrid origin mesh source)
    let Q (s : ℝ) (ω : Ω) := scale * (∑ i, ((p s).diff s ω i)^2)
    let clock := min 1 (density : ℝ)
    let A := C * (Real.sqrt (width / clock) / clock)
    let dissipation := (2 * mean + (2 * A * s₀^(-(1/2) : ℝ)) / first + (b - first) * exterior + noiseBound) / (4/5 : ℝ)
    let averageBound := (16 * ((Nat.clog 2 (radius + 1) : ℕ) : ℝ)^2 * (mesh + 2 * δ)^2) * dissipation / (b - a) +
      (4 * (massError / (2 * (radius : ℝ) + 1))^2 + 2 * approximation^2)
    (∀ ω ∈ good, (∫ s in first..second, Q s ω) / (second - first) ≤ mean) →
    (∀ s ∈ Icc first second, P (good ∩ {ω | noiseBound <
      |shortRangeComparisonEnergyRemainder scale s (p s).diff ((p s).drift scale σ) ω b|}) ≤ ε) →
    (∀ ω ∈ good, ∀ s ∈ Icc first second, ∀ t ∈ Icc s b,
      let E := scale * shortRangeDirichletEnergy (rate t ω) ((p s).diff t ω)
      |(p s).drift scale σ t ω + E| ≤ (1/5 : ℝ) * E +
        C * Real.sqrt (width / (clock * (t - s + s₀))) * ((t + s)⁻¹ / (clock * (t - s + s₀))) + exterior) →
    (∀ ω ∈ good, ∀ s ∈ Icc first second, ∀ t ∈ Icc a b,
      |scale * ((∑ i ∈ shortRangeIndexBlock center radius, (p s).weight t ω i) -
        (∑ i ∈ shortRangeIndexBlock center radius, (p s).value t ω i))| ≤ massError) →
    (∀ ω ∈ good, ∀ s ∈ Icc first second, ∀ t ∈ Icc a b,
      |scale * (p s).value t ω center - ζ t| ≤ approximation) →
    P (good ∩ {ω | averageBound < (∫ t in a..b, (U ω 0 t center source - ζ t)^2) / (b - a)}) ≤
      ε₀ + ε / 2⁻¹ := by
  intro p U rate ζ Q clock A dissipation averageBound hMean hNoise hDrift hMass hProfile
  have ha : 0 < a := hFirst.trans (hStart.trans_le hSecond)
  have hLower : 0 ≤ first := hFirst.le
  have hSecondLast : second ≤ last := hSecond.trans (hab.le.trans hb)
  have hGoodStart := measure_good_no_shortRangeKernelCauchyComparisonStart_le P path hPath position r hPosition hParticle
    left right cutoffRadius hScale.le amplitude σ source origin mesh hDensity hCutoff h₀ hLower hStart hSecondLast good
    hGoodMeas hGood hDistinct hPositionPath hMean₀ noiseBound hMean hNoise
  refine (measure_mono ?_).trans hGoodStart
  intro ω hω
  refine ⟨hω.1,?_⟩
  intro hx
  obtain ⟨s,hs,hsQ,hsNoise⟩ := hx
  have hsPos := hFirst.trans_le hs.1
  have hsa : s ≤ a := hs.2.trans hSecond
  have hsLast : s ∈ Icc (0 : ℝ) last := ⟨hsPos.le,hs.2.trans hSecondLast⟩
  have hbS : b ∈ Icc s last := ⟨hsa.trans hab.le,hb⟩
  have hR (i : Fin n) : ContinuousOn (fun t => r t ω i) (Icc s last) :=
    (hParticleCont ω hω.1 i).mono (Icc_subset_Icc_left hs.1)
  have hE := integral_shortRangeKernelCauchyComparisonEnergy_le path position r left right cutoffRadius hScale.le
    amplitude σ source origin mesh hDensity hCutoff h₀ hsPos hsLast hbS hδwidth hC ω (hDistinct ω hω.1)
    (hPositionPath ω hω.1) hR (hDrift ω hω.1 s hs) hsNoise
  have hA : 0 ≤ 2 * A * s₀^(-(1/2) : ℝ) := by unfold A; positivity
  have hAup := div_le_div_of_nonneg_left hA hFirst hs.1
  have hExtUp := mul_le_mul_of_nonneg_right (sub_le_sub_left hs.1 b) hExt
  have hInt : (∫ t in s..b, scale * shortRangeDirichletEnergy (rate t ω) ((p s).diff t ω)) ≤ dissipation := by
    refine hE.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    change Q s ω + (2 * A * s₀^(-(1/2) : ℝ)) / s + (b - s) * exterior + noiseBound ≤ _
    linarith only [hsQ,hAup,hExtUp]
  have hObs := integral_shortRangeKernelCauchyComparison_sq_average_le path position r left right cutoffRadius hScale
    hNormalize center source hWidth hLeft hRight origin hMesh hδ hDensity hCutoff h₀ hsLast hsa ha hab hb ω
    (hDistinct ω hω.1) (hPositionPath ω hω.1) hR (hOrder ω hω.1) (hRigid ω hω.1) hMass₀ hApprox₀
    (hMass ω hω.1 s hs) (hProfile ω hω.1 s hs) hInt
  exact (not_lt_of_ge hObs) hω.2

end LevyProbe
