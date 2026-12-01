module

public import Gaussian.ShortRangeComparisonAugmentedRankTail
public import Gaussian.ShortRangeComparisonFixedRemainder
public import Gaussian.ShortRangeComparisonAllSources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed endpoint of the actual comparison-energy martingale, uniformly in the auxiliary start. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace LevyProbe

/-- The fixed-end energy remainder on an augmented rank Brownian
filtration, uniform over the auxiliary-start window. -/
theorem measure_good_shortRangeComparison_augmented_fixed_remainder_le
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (m : ℝ≥0 → MeasurableSpace Ω) (hm : Monotone m) (rank : Fin n → ℝ≥0 → Ω → ℝ)
    (hRank : ∀ i, IsFilteredPreBrownianReal (dysonAugmentedFiltration P m hm) (rank i) P)
    (hLaw : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω i => rank i t ω-rank i s ω)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (t-s)) P)
    (hFresh : ∀ s t : ℝ≥0, s ≤ t → Indep ((dysonAugmentedFiltration P m hm) s)
      (MeasurableSpace.comap (fun ω i => rank i t ω-rank i s ω) inferInstance) P)
    {s b : ℝ≥0} (hs : 0 < s) (hb : s ≤ b)
    (path : Ω → ShortRangeParticlePath n 0 (b:ℝ)) (hPath : Measurable path)
    (position particle : ℝ → Ω → Fin n → ℝ)
    (hPosition : ∀ i, Measurable (fun q : ℝ × Ω => position q.1 q.2 i))
    (hParticle : ∀ i, Measurable (fun q : ℝ × Ω => particle q.1 q.2 i))
    (hPositionAdapted : ∀ t : ℝ≥0, t ∈ Icc s b →
      Measurable[dysonAugmentedFiltration P m hm t] (position t))
    (prefixPath : (t : ℝ≥0) → Ω → ShortRangeParticlePath n 0 (t:ℝ))
    (hPrefix : ∀ t : ℝ≥0, t ∈ Icc s b →
      Measurable[dysonAugmentedFiltration P m hm t] (prefixPath t))
    (hPrefixEq : ∀ (t : ℝ≥0) (ht : t ∈ Icc s b), ∀ᵐ ω ∂P,
      path ω ∈ shortRangeDistinctParticlePaths n 0 b ∧
      prefixPath t ω ∈ shortRangeDistinctParticlePaths n 0 t ∧
      ∀ u (hu : u ∈ Icc (0:ℝ) (t:ℝ)),
        path ω ⟨u,Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht.2) hu⟩ = prefixPath t ω ⟨u,hu⟩)
    (left right radius : ℕ) (source : Fin n) (origin : ℝ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {ρlo ρhi : ℝ} (hρlo : 0 < ρlo) (hDensityLo : ρlo ≤ (density:ℝ)) (hDensityHi : (density:ℝ) ≤ ρhi)
    {s₀ first L peak far η C₀ : ℝ}
    (h₀ : 0 < s₀) (h₀₁ : s₀ ≤ 2*(s:ℝ)) (hFirst : 0 < first) (hFirstSize : 1 ≤ (n:ℝ)*first)
    (hFirstS : first ≤ (s:ℝ)) (hPeak₀ : 0 ≤ peak) (hFar₀ : 0 ≤ far)
    (hC₀ : 0 ≤ C₀) (hStartMesh : ((b:ℝ)-s)/(n:ℝ) ≤ s₀)
    (good : Set Ω) (hGood : MeasurableSet good) (core : Finset (Fin n))
    (hDistinct : ∀ ω ∈ good, path ω ∈ shortRangeDistinctParticlePaths n 0 b)
    (hPositionPath : ∀ ω ∈ good, ∀ t : Icc (0:ℝ) (b:ℝ), position t.val ω = path ω t)
    (hParticleCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => particle t ω i) (Icc (s:ℝ) b)) :
    let N := (n:ℝ)
    let G := N^η
    let scale := N⁻¹
    let σ := Real.sqrt (2*scale)
    let mesh := (N*(density:ℝ))⁻¹
    let C := shortRangeComparisonKernelBracketConstant ρlo ρhi (1/ρlo) L peak far
    let p := shortRangeKernelCauchyComparisonPaths path position particle left right radius scale N
      source origin mesh density cutoff s₀ s
    C ≤ C₀*G^2 →
    (∀ ω ∈ good, ∀ u t : ℝ≥0, s ≤ u → u ≤ t → t ≤ b → ∀ i,
      position t ω i-position u ω i = σ*(rank i t ω-rank i u ω)+(∫ v in (u:ℝ)..t, particle v ω i)) →
    (∀ t ∈ Icc (s:ℝ) b, mesh ≤ Real.pi*(density:ℝ)*(t-s+s₀)) →
    (∀ t ∈ Icc (s:ℝ) b, 2*(t-s+s₀)*(density:ℝ)/(cutoff:ℝ)*(Real.pi+1) ≤ L) →
    (∀ ω ∈ good, ∀ t ∈ Icc (s:ℝ) b, ∀ i, p.weight t ω i ≤ peak/t) →
    (∀ ω ∈ good, ∀ t ∈ Icc (s:ℝ) b, ∀ i ∈ core,
      |position t ω i-flatParticleGrid origin mesh i| ≤ Real.pi*(density:ℝ)*(t-s+s₀)) →
    (∀ ω ∈ good, ∀ t ∈ Icc (s:ℝ) b, ∀ i ∉ core, |p.grad t ω i| ≤ far/(t-s+s₀)) →
    P (good ∩ {ω | 64*C₀^2*G^5/(first*Real.sqrt (N*s₀)) <
      |shortRangeComparisonEnergyRemainder scale s p.diff (p.drift scale σ) ω b|}) ≤
      ((n+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(N^(2*η))/2))) := by
  intro N G scale σ mesh C p hCSize hEq hGrid hClock hPeak hRigid hFar
  have hn : 0 < n := Nat.zero_lt_of_lt source.isLt
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hScale : 0 < scale := inv_pos.mpr hN
  have hρhi : 0 ≤ ρhi := (hρlo.le.trans hDensityLo).trans hDensityHi
  have hC : 0 < C := by unfold C shortRangeComparisonKernelBracketConstant; positivity
  let τ := 8*scale*C^2*G
  have hτ : 0 < τ := by unfold τ G; positivity
  have hBounds := measure_good_shortRangeComparisonAugmentedRankRemainder_uniform_exp_le
    m hm rank hRank hLaw hFresh hs (show (0:ℝ) ≤ (s:ℝ) from s.coe_nonneg) hb path hPath
    position particle hPosition hParticle hPositionAdapted prefixPath hPrefix hPrefixEq
    left right radius source origin hDensity hCutoff hρlo hDensityLo hDensityHi
    h₀ h₀₁ hPeak₀ hFar₀ hτ hStartMesh good hGood core hDistinct hPositionPath hParticleCont
    hEq hGrid hClock hPeak hRigid hFar
  have hExponent : -(τ^2)/(128*scale^2*C^4) = -(N^(2*η))/2 :=
    shortRangeComparisonEnergy_scaled_gaussian_exponent hn hScale hC η
  rw [hExponent] at hBounds
  have hSize : τ ≤ (8*C₀^2*G^5)*N⁻¹ := by
    have hPow := (sq_le_sq₀ hC.le (show 0 ≤ C₀*G^2 by positivity)).mpr hCSize
    calc
      τ = (8*scale)*(C^2*G) := by unfold τ; ring
      _ ≤ (8*scale)*((C₀*G^2)^2*G) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (show 0 ≤ G by positivity)) (by positivity)
      _ = _ := by unfold scale; ring
  have hReady := measure_good_shortRangeComparisonEnergyRemainder_fixed_end_le
    P p.diff (p.drift scale σ) good hN h₀ hFirst hFirstSize hFirstS
    (show (b:ℝ) ∈ Icc (s:ℝ) (b:ℝ) from ⟨NNReal.coe_le_coe.mpr hb,le_rfl⟩)
    (show 0 ≤ 8*C₀^2*G^5 by positivity) hSize hBounds
  rw [show 8*(8*C₀^2*G^5) = 64*C₀^2*G^5 by ring] at hReady
  exact hReady

end LevyProbe
