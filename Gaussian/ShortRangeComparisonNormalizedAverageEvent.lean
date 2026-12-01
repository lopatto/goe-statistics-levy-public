module

public import Gaussian.ShortRangeComparisonAverageEvent
public import Gaussian.ShortRangeComparisonAverageScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual long comparison average on the fixed (t₁/2) to (2t₁) window.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace LevyProbe

/-- The actual selected cutoff kernel satisfies the normalized
squared time-average estimate of (3.160) on one common long window.
The sole random threshold in the start selection is the fixed-end
Itô remainder for that same profile. -/
theorem measure_good_shortRangeComparison_normalized_average_failure_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last) (hPath : Measurable path)
    (position r : ℝ → Ω → Fin n → ℝ)
    (hPosition : ∀ i, Measurable (fun q : ℝ × Ω => position q.1 q.2 i))
    (hParticle : ∀ i, Measurable (fun q : ℝ × Ω => r q.1 q.2 i))
    (left right cutoffRadius : ℕ) (σ : ℝ) (center source : Fin n) {radius : ℕ}
    (hWidth : 2*radius ≤ cutoffRadius) (hBlock : cutoffRadius ≤ 2*radius+1)
    (hLeft : radius ≤ center.val) (hRight : center.val+radius < n)
    (origin : ℝ) {mesh δ : ℝ} (hMesh : 0 < mesh) (hδ : 0 ≤ δ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s₀ first t₁ : ℝ} (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ first) (hSize : 1 ≤ (n:ℝ)*s₀)
    (hTime : 2*first ≤ t₁/2) (hLast : 2*t₁ ≤ last) (hRoom : (n:ℝ)*t₁ ≤ (cutoffRadius:ℝ))
    (good : Set Ω) (hGoodMeas : MeasurableSet good) {ε₀ ε : ℝ≥0∞} (hGood : P goodᶜ ≤ ε₀)
    (hDistinct : ∀ ω ∈ good, path ω ∈ shortRangeDistinctParticlePaths n 0 last)
    (hPositionPath : ∀ ω ∈ good, ∀ t : Icc (0:ℝ) last, position t.val ω = path ω t)
    (hParticleCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => r t ω i) (Icc first last))
    (hOrder : ∀ ω ∈ good, ∀ t ∈ Icc (t₁/2) (2*t₁), StrictMono (position t ω))
    (hRigid : ∀ ω ∈ good, ∀ t ∈ Icc (t₁/2) (2*t₁), ∀ i ∈ shortRangeIndexBlock center radius,
      |position t ω i-flatParticleGrid origin mesh i| ≤ δ)
    {width C exterior mean noiseBound massError approximation K : ℝ}
    (hWidth₀ : 0 ≤ width) (hC : 0 ≤ C) (hExt : 0 ≤ exterior) (hMean₀ : 0 < mean)
    (hNoise₀ : 0 ≤ noiseBound) (hMass₀ : 0 ≤ massError) (hApprox₀ : 0 ≤ approximation) (hK : 0 ≤ K) :
    let N := (n:ℝ)
    let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position r left right cutoffRadius
      N⁻¹ N source origin mesh density cutoff s₀ s
    let U (ω : Ω) := shortRangeRatePathKernel (shortRangeParticleRatePath left right cutoffRadius N⁻¹ (path ω))
    let rate (t : ℝ) (ω : Ω) := shortRangeIndexRate left right cutoffRadius N⁻¹ (position t ω)
    let ζ (t : ℝ) := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff
      (flatParticleGrid origin mesh center-flatParticleGrid origin mesh source)
    let Q (s : ℝ) (ω : Ω) := N⁻¹*(∑ i, ((p s).diff s ω i)^2)
    let clock := min 1 (density:ℝ)
    let A := C*(Real.sqrt (width/clock)/clock)
    let dissipation := (2*mean+(2*A*s₀^(-(1/2):ℝ))/first+(2*t₁-first)*exterior+noiseBound)/(4/5:ℝ)
    let sobolev := 16*((Nat.clog 2 (radius+1):ℕ):ℝ)^2*(mesh+2*δ)^2
    let power := (first/t₁)^2+(N*t₁/(cutoffRadius:ℝ))^4+
      (t₁/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first)
    (∀ ω ∈ good, (∫ s in first..(2*first), Q s ω)/(2*first-first) ≤ mean) →
    (∀ s ∈ Icc first (2*first), P (good ∩ {ω | noiseBound <
      |shortRangeComparisonEnergyRemainder N⁻¹ s (p s).diff ((p s).drift N⁻¹ σ) ω (2*t₁)|}) ≤ ε) →
    (∀ ω ∈ good, ∀ s ∈ Icc first (2*first), ∀ t ∈ Icc s (2*t₁),
      let E := N⁻¹*shortRangeDirichletEnergy (rate t ω) ((p s).diff t ω)
      |(p s).drift N⁻¹ σ t ω+E| ≤ (1/5:ℝ)*E+
        C*Real.sqrt (width/(clock*(t-s+s₀)))*((t+s)⁻¹/(clock*(t-s+s₀)))+exterior) →
    (∀ ω ∈ good, ∀ s ∈ Icc first (2*first), ∀ t ∈ Icc (t₁/2) (2*t₁),
      |N⁻¹*((∑ i ∈ shortRangeIndexBlock center radius, (p s).weight t ω i)-
        (∑ i ∈ shortRangeIndexBlock center radius, (p s).value t ω i))| ≤ massError) →
    (∀ ω ∈ good, ∀ s ∈ Icc first (2*first), ∀ t ∈ Icc (t₁/2) (2*t₁),
      |N⁻¹*(p s).value t ω center-ζ t| ≤ approximation) →
    sobolev ≤ K/N^2 →
    dissipation ≤ (K/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first) →
    massError ≤ K*((N*t₁)/(cutoffRadius:ℝ)+(N*t₁)⁻¹) →
    approximation ≤ K*(first/t₁)/(N*t₁) →
    P (good ∩ {ω | (9*K^2/(N*t₁)^2)*power <
      (∫ t in (t₁/2)..(2*t₁), (U ω 0 t center source-ζ t)^2)/(2*t₁-t₁/2)}) ≤ ε₀+ε/2⁻¹ := by
  intro N p U rate ζ Q clock A dissipation sobolev power hMean hNoise hDrift hMass hProfile hSob hEnergy hMassScale hProfileScale
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt source.isLt)
  have hScale : 0 < N⁻¹ := inv_pos.mpr hN
  have hFirst : 0 < first := h₀.trans_le h₀₁
  have hStart : first < 2*first := by linarith only [hFirst]
  have hFirst₁ : first ≤ t₁ := by linarith only [hFirst,hTime]
  have ht₁ : 0 < t₁ := hFirst.trans_le hFirst₁
  have hObs : t₁/2 < 2*t₁ := by linarith only [ht₁]
  have hEnergy₀ : 0 ≤ dissipation := by
    unfold dissipation A
    have hClock : 0 < clock := lt_min zero_lt_one hDensity
    have hTime : 0 ≤ 2*t₁-first := by linarith only [ht₁,hFirst₁]
    positivity
  have hRaw := measure_good_shortRangeKernelCauchyComparison_sq_average_gt_le
    P path hPath position r hPosition hParticle left right cutoffRadius hScale
    (inv_mul_cancel₀ hN.ne') σ center source hWidth hLeft hRight origin hMesh hδ hDensity hCutoff
    h₀ hFirst hStart hTime hObs hLast good hGoodMeas hGood hDistinct hPositionPath hParticleCont hOrder hRigid
    hWidth₀ hC hExt hMean₀ hMass₀ hApprox₀ hMean hNoise hDrift hMass hProfile
  have hScaleBudget := shortRangeComparison_average_error_le hN h₀ h₀₁ hFirst₁ hSize hRoom
    (by exact_mod_cast hBlock : (cutoffRadius:ℝ) ≤ 2*(radius:ℝ)+1)
    hK hEnergy₀ hMass₀ hApprox₀ hSob hEnergy hMassScale hProfileScale
  have hLength : t₁ ≤ 2*t₁-t₁/2 := by linarith only [ht₁]
  have hD : 0 ≤ sobolev*dissipation := mul_nonneg (by unfold sobolev; positivity) hEnergy₀
  have hBound :
      sobolev*dissipation/(2*t₁-t₁/2)+
        (4*(massError/(2*(radius:ℝ)+1))^2+2*approximation^2) ≤ (9*K^2/(N*t₁)^2)*power :=
    (add_le_add (div_le_div_of_nonneg_left hD ht₁ hLength) le_rfl).trans hScaleBudget
  refine (measure_mono ?_).trans hRaw
  intro ω hω
  exact ⟨hω.1,hBound.trans_lt hω.2⟩

end LevyProbe
