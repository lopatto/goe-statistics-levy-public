module

public import Gaussian.ShortRangeComparisonCauchyObservables
public import Gaussian.ShortRangeComparisonDriftIntegral
import Mathlib.Tactic.Positivity

/-! Integrated comparison energy on actual collision-free shortened paths.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory Filter
open scoped BigOperators NNReal

namespace LevyProbe

/-- On the actual selected path, the two observable integrands are
continuous on each collision-free compact interval. The signed drift
estimate and endpoint noise control therefore yield exact normalized
dissipation (3.158), with zero extra core force. -/
theorem integral_shortRangeKernelCauchyComparisonEnergy_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right radius : ℕ)
    {scale : ℝ} (hScale : 0 ≤ scale) (amplitude σ : ℝ) (source : Fin n) (origin mesh : ℝ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ b width C exterior noiseBound : ℝ}
    (h₀ : 0 < s₀) (h₁ : 0 < s₁) (hs₁ : s₁ ∈ Icc start last) (hb : b ∈ Icc s₁ last)
    (hWidth : 0 ≤ width) (hC : 0 ≤ C) (ω : Ω)
    (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n start last)
    (hPosition : ∀ t : Icc start last, position t.val ω = path ω t)
    (hParticle : ∀ i, ContinuousOn (fun t => r t ω i) (Icc s₁ last)) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right radius scale amplitude source
      origin mesh density cutoff s₀ s₁
    let rate (t : ℝ) := shortRangeIndexRate left right radius scale (position t ω)
    let E (t : ℝ) := scale * shortRangeDirichletEnergy (rate t) (p.diff t ω)
    let clock := min 1 (density : ℝ)
    let A := C * (Real.sqrt (width / clock) / clock)
    (∀ t ∈ Icc s₁ b, |p.drift scale σ t ω + E t| ≤ (1/5 : ℝ) * E t +
      C * Real.sqrt (width / (clock * (t - s₁ + s₀))) * ((t + s₁)⁻¹ / (clock * (t - s₁ + s₀))) + exterior) →
    |shortRangeComparisonEnergyRemainder scale s₁ p.diff (p.drift scale σ) ω b| ≤ noiseBound →
    (∫ t in s₁..b, E t) ≤
      (scale * (∑ i, (p.diff s₁ ω i)^2) + (2 * A * s₀^(-(1/2) : ℝ)) / s₁ +
        (b - s₁) * exterior + noiseBound) / (4/5 : ℝ) := by
  intro p rate E clock A hSigned hNoise
  have hScope : Icc s₁ b ⊆ Icc s₁ last := Icc_subset_Icc_right hb.2
  have hClock : 0 < clock := lt_min zero_lt_one hDensity
  have hCont := continuousOn_shortRangeKernelCauchyComparisonPaths_observables path position r left right radius hScale
    amplitude source origin mesh hDensity hCutoff h₀ hs₁ scale σ hDistinct hPosition hParticle
  have hD : IntervalIntegrable (fun t => p.drift scale σ t ω) volume s₁ b :=
    (hCont.2.2.mono hScope).intervalIntegrable_of_Icc hb.1
  have hDiff (i : Fin n) : ContinuousOn (fun t => p.diff t ω i) (Icc s₁ b) := (hCont.1 i).mono hScope
  have hRate (i j : Fin n) : ContinuousOn (fun t => rate t i j) (Icc s₁ b) :=
    (continuousOn_shortRangeComparisonKernelRate path position left right radius scale hDistinct hPosition i j).mono
      (Icc_subset_Icc hs₁.1 hb.2)
  have hE : IntervalIntegrable E volume s₁ b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hb.1
    unfold E shortRangeDirichletEnergy
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hRate i j).mul (((hDiff j).sub (hDiff i)).pow 2)).const_mul scale
  have h := integral_shortRangeComparisonEnergy_le_of_signedDrift p rate ω (F := 0) hScale h₀ h₁ hb.1 hClock
    hWidth hC le_rfl hE hD (fun t ht => by simpa only [add_zero] using hSigned t ht) hNoise
  simpa only [zero_div,zero_mul,add_zero] using h

end LevyProbe
