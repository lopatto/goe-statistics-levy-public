module

public import Gaussian.ShortRangeComparisonActualBlockMass
public import Gaussian.ShortRangeComparisonAverageFromEnergy
public import Gaussian.ShortRangeRigidityRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Squared time-average transfer for the actual ordered shortened kernel. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open Set MeasureTheory Filter
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the normalized integrated comparison
energy bounds the long-window average of the actual kernel entry.
The observation block has half the jump radius so every pair used in
the Sobolev step is retained by the actual cutoff. -/
theorem integral_shortRangeKernelCauchyComparison_sq_average_le
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right cutoffRadius : ℕ)
    {scale amplitude : ℝ} (hScale : 0 < scale) (hNormalize : scale * amplitude = 1)
    (center source : Fin n) {radius : ℕ} (hWidth : 2 * radius ≤ cutoffRadius)
    (hLeft : radius ≤ center.val) (hRight : center.val + radius < n)
    (origin : ℝ) {mesh δ : ℝ} (hMesh : 0 < mesh) (hδ : 0 ≤ δ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ s₁ a b : ℝ} (h₀ : 0 < s₀) (hs₁ : s₁ ∈ Icc 0 last) (hsₐ : s₁ ≤ a)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ last) (ω : Ω)
    (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n 0 last)
    (hPosition : ∀ t : Icc (0 : ℝ) last, position t.val ω = path ω t)
    (hParticleCont : ∀ i, ContinuousOn (fun t => r t ω i) (Icc s₁ last))
    (hOrder : ∀ t ∈ Icc a b, StrictMono (position t ω))
    (hRigid : ∀ t ∈ Icc a b, ∀ i ∈ shortRangeIndexBlock center radius,
      |position t ω i - flatParticleGrid origin mesh i| ≤ δ)
    {massError approximation energyBound : ℝ} (hMassError : 0 ≤ massError) (hApprox : 0 ≤ approximation) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right cutoffRadius scale amplitude source
      origin mesh density cutoff s₀ s₁
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right cutoffRadius scale (path ω))
    let rate (t : ℝ) := shortRangeIndexRate left right cutoffRadius scale (position t ω)
    let ζ (t : ℝ) := mesh * truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff
      (flatParticleGrid origin mesh center - flatParticleGrid origin mesh source)
    (∀ t ∈ Icc a b, |scale * ((∑ i ∈ shortRangeIndexBlock center radius, p.weight t ω i) -
      (∑ i ∈ shortRangeIndexBlock center radius, p.value t ω i))| ≤ massError) →
    (∀ t ∈ Icc a b, |scale * p.value t ω center - ζ t| ≤ approximation) →
    (∫ t in s₁..b, scale * shortRangeDirichletEnergy (rate t) (p.diff t ω)) ≤ energyBound →
    (∫ t in a..b, (U 0 t center source - ζ t)^2) / (b - a) ≤
      (16 * ((Nat.clog 2 (radius + 1) : ℕ) : ℝ)^2 * (mesh + 2 * δ)^2) * energyBound / (b - a) +
      (4 * (massError / (2 * (radius : ℝ) + 1))^2 + 2 * approximation^2) := by
  intro p U rate ζ hMass hProfile hEnergyWhole
  let c := scale / (mesh + 2 * δ)^2
  let w (t : ℝ) := p.weight t ω
  let f (t : ℝ) := p.value t ω
  let E (t : ℝ) := scale * shortRangeDirichletEnergy (rate t) (p.diff t ω)
  have hc : 0 < c := by unfold c; positivity
  have hScope : Icc s₁ b ⊆ Icc s₁ last := Icc_subset_Icc_right hb
  have hScopeₐ : Icc a b ⊆ Icc (0 : ℝ) last := Icc_subset_Icc ha.le hb
  have hShort : Icc a b ⊆ Icc s₁ b := Icc_subset_Icc_left hsₐ
  have hRateNN (t : ℝ) (i j : Fin n) : 0 ≤ rate t i j :=
    shortRangeIndexRate_nonneg left right cutoffRadius hScale.le (position t ω) i j
  have hC := continuousOn_shortRangeKernelCauchyComparisonPaths_observables path position r left right cutoffRadius
    hScale.le amplitude source origin mesh hDensity hCutoff h₀ hs₁ scale 0 hDistinct hPosition hParticleCont
  have hcDiff (i : Fin n) : ContinuousOn (fun t => p.diff t ω i) (Icc s₁ b) := (hC.1 i).mono hScope
  have hRateCont (i j : Fin n) : ContinuousOn (fun t => rate t i j) (Icc s₁ b) :=
    (continuousOn_shortRangeComparisonKernelRate path position left right cutoffRadius scale hDistinct hPosition i j).mono
      (Icc_subset_Icc hs₁.1 hb)
  have hEnergyInt : IntervalIntegrable E volume s₁ b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hsₐ.trans hab.le)
    unfold E shortRangeDirichletEnergy
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hRateCont i j).mul (((hcDiff j).sub (hcDiff i)).pow 2)).const_mul scale
  have hEnergyLocal : (∫ t in a..b, E t) ≤ energyBound := by
    refine (intervalIntegral.integral_mono_interval hsₐ hab.le le_rfl ?_ hEnergyInt).trans hEnergyWhole
    exact Eventually.of_forall fun t => mul_nonneg hScale.le
      (shortRangeDirichletEnergy_nonneg (hRateNN t) (p.diff t ω))
  have hFInt : IntervalIntegrable (fun t => (scale * w t center - ζ t)^2) volume a b := by
    have hW := shortRangeComparisonKernelWeight_solution path position left right cutoffRadius hScale.le amplitude
      source (hs₁.1.trans hs₁.2) hDistinct hPosition
    have hWC : ContinuousOn (fun t => w t center) (Icc a b) :=
      ((continuous_apply center).comp_continuousOn hW.continuousOn).mono hScopeₐ
    have hζ : ContinuousOn ζ (Icc a b) := by
      intro t ht
      exact ((hasDerivAt_truncatedCauchyLebesgueDensity (ha.trans_le ht.1) hDensity hCutoff
        (flatParticleGrid origin mesh center - flatParticleGrid origin mesh source)).continuousAt.const_mul mesh).continuousWithinAt
    exact (((hWC.const_mul scale).sub hζ).pow 2).intervalIntegrable_of_Icc hab.le
  have hLower (t : ℝ) (ht : t ∈ Icc a b) (i : Fin n) (hi : i ∈ shortRangeIndexBlock center radius)
      (j : Fin n) (hj : j ∈ shortRangeIndexBlock center radius) (hij : i ≠ j) :
      c * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ ≤ rate t i j :=
    shortRangeIndexRate_lower_on_block center hWidth hScale.le hMesh hδ (hOrder t ht) (hRigid t ht) i hi j hj hij
  have h := integral_shortRangeProfileComparison_sq_le_of_integrated_energy hab center radius hLeft hRight
    rate w f ζ hScale hc hMassError hApprox (fun t _ => hRateNN t) hLower hMass hProfile hFInt
    (hEnergyInt.mono (by rw [uIcc_of_le hab.le,uIcc_of_le (hsₐ.trans hab.le)]; exact hShort) le_rfl) hEnergyLocal
  have hKernel (t : ℝ) (ht : t ∈ Icc a b) : scale * w t center = U 0 t center source := by
    have hW := shortRangeComparisonKernelWeight_eq_scaled_column path left right cutoffRadius hScale.le
      amplitude source (hScopeₐ ht) ω
    change scale * shortRangeComparisonKernelWeight path left right cutoffRadius scale amplitude source t ω center = _
    rw [hW,← mul_assoc,hNormalize,one_mul]
  have hIntegrals : (∫ t in a..b, (scale * w t center - ζ t)^2) = ∫ t in a..b, (U 0 t center source - ζ t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    change (scale * w t center - ζ t)^2 = (U 0 t center source - ζ t)^2
    rw [hKernel t ht]
  rw [hIntegrals] at h
  apply h.trans_eq
  have hPref : 2 * scale * (2 * (↑(Nat.clog 2 (radius + 1)) : ℝ)^2 * (4 / c)) =
      16 * (↑(Nat.clog 2 (radius + 1)) : ℝ)^2 * (mesh + 2 * δ)^2 := by
    unfold c
    field_simp [hScale.ne']
    ring
  rw [hPref]

end LevyProbe
