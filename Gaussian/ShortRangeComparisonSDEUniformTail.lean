module

public import Gaussian.ShortRangeComparisonSDETail
public import Gaussian.ShortRangeComparisonPowerTail
import Mathlib.Tactic.Positivity

/-! Complete two-time martingale remainder bound from the integrated comparison dynamics. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the LSY v4 (3.115) estimate for all start
and end times, with a Gaussian failure bound and at most `n+1` starts
in the deterministic covering grid. -/
theorem measure_good_shortRangeComparisonEnergyRemainder_uniform_exp_le_of_integrated
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (p : ShortRangeComparisonPaths Ω ι) (ℱ : Filtration ℝ≥0 (‹MeasurableSpace Ω›))
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (hLaw : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω i => B i t ω-B i s ω)
      (Measure.pi fun _ : ι => gaussianReal 0 (t-s)) P)
    (hFresh : ∀ s t : ℝ≥0, s ≤ t → Indep (ℱ s)
      (MeasurableSpace.comap (fun ω i => B i t ω-B i s ω) inferInstance) P)
    {s₁ b : ℝ≥0} {s₀ scale σ C M η : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁)
    (h₀₁ : s₀ ≤ 2*(s₁:ℝ)) (hb : s₁ ≤ b) (hScale : 0 < scale) (hVariance : σ^2 = 2*scale)
    (hC : 0 < C) (hM : 1 ≤ M) (hη : 0 < η) {n : ℕ} (hn : 0 < n)
    (hMesh : ((b:ℝ)-s₁)/(n:ℝ) ≤ s₀)
    (hDiffMeas : ∀ t, Measurable (p.diff t))
    (hDiffAdapted : ∀ t : ℝ≥0, t ∈ Icc s₁ b → Measurable[ℱ t] (p.diff t))
    (hGradAdapted : ∀ t : ℝ≥0, t ∈ Icc s₁ b → Measurable[ℱ t] (p.grad t))
    (hHessAdapted : ∀ t : ℝ≥0, t ∈ Icc s₁ b → Measurable[ℱ t] (p.hess t))
    (hDriftMeas : Measurable (fun q : ℝ × Ω => p.drift scale σ q.1 q.2))
    (hAmplitudeMeas : ∀ i, Measurable (fun q : ℝ × Ω => p.amplitudeDrift q.1 q.2 i))
    (hParticleMeas : ∀ i, Measurable (fun q : ℝ × Ω => p.particleDrift q.1 q.2 i))
    (good : Set Ω) (hGood : MeasurableSet good)
    (hEq : ∀ ω ∈ good, p.IntegratedOn B σ s₁ b ω)
    (hProfile : ∀ ω ∈ good, ShortRangeComparisonProfileTaylorOn p.profile s₁ b M ω)
    (hDiffCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.diff t ω i) (Icc (s₁:ℝ) b))
    (hDriftCont : ∀ ω ∈ good, ContinuousOn (fun t => p.drift scale σ t ω) (Icc (s₁:ℝ) b))
    (hAmplitudeCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.amplitudeDrift t ω i) (Icc (s₁:ℝ) b))
    (hParticleCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => p.particleDrift t ω i) (Icc (s₁:ℝ) b))
    (hDiff : ∀ ω ∈ good, ∀ t ∈ Icc (s₁:ℝ) b, ∀ i, |p.diff t ω i| ≤ C/(t+s₁))
    (hGrad : ∀ ω ∈ good, ∀ t ∈ Icc (s₁:ℝ) b, ∀ i, |p.grad t ω i| ≤ C/((t+s₁)*(t-s₁+s₀)))
    (hMass : ∀ ω ∈ good, ∀ t ∈ Icc (s₁:ℝ) b, scale*(∑ i, |p.grad t ω i|) ≤ C/(t-s₁+s₀)) :
    P (good ∩ {ω | ∃ u ∈ Icc (s₁:ℝ) b, ∃ v ∈ Icc u (b:ℝ),
      (8*η)*Real.sqrt (shortRangeBracketBudget s₀ s₁ u) <
        |shortRangeComparisonEnergyRemainder scale u p.diff (p.drift scale σ) ω v|}) ≤
      ((n+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-η^2/(128*scale^2*C^4)))) := by
  have h1 : 0 < (s₁:ℝ) := by exact_mod_cast h₁
  have hb' : (s₁:ℝ) ≤ b := by exact_mod_cast hb
  apply measure_good_shortRangeComparisonEnergyRemainder_uniform_exp_le_from_sections P hScale hC
    p.diff (p.drift scale σ) h₀ h1 h₀₁ hb' hη.le hn hMesh good hDriftCont
  intro q hq
  let a : ℝ≥0 := ⟨q,s₁.coe_nonneg.trans hq.1⟩
  have ha : s₁ ≤ a := NNReal.coe_le_coe.mp hq.1
  have hab : a ≤ b := NNReal.coe_le_coe.mp hq.2
  have hSub : Icc (a:ℝ) (b:ℝ) ⊆ Icc (s₁:ℝ) (b:ℝ) := Icc_subset_Icc_left hq.1
  have hSubNN : Icc a b ⊆ Icc s₁ b := Icc_subset_Icc_left ha
  have hE (ω : Ω) (hω : ω ∈ good) : p.IntegratedOn B σ a b ω := by
    constructor
    · exact fun s t hs ht ht' => (hEq ω hω).weightEq s t (ha.trans hs) ht ht'
    · exact fun s t hs ht ht' => (hEq ω hω).positionEq s t (ha.trans hs) ht ht'
  have hT (ω : Ω) (hω : ω ∈ good) : ShortRangeComparisonProfileTaylorOn p.profile a b M ω := by
    refine ⟨fun t ht => (hProfile ω hω).gradBound t (hSub ht),fun t ht => (hProfile ω hω).hessBound t (hSub ht),
      fun t ht => (hProfile ω hω).lipschitz t (hSub ht),fun t ht => (hProfile ω hω).linear t (hSub ht),
      fun t ht => (hProfile ω hω).quadratic t (hSub ht)⟩
  have hThreshold : 0 < η*Real.sqrt (shortRangeBracketBudget s₀ s₁ q) :=
    mul_pos hη (Real.sqrt_pos_of_pos (shortRangeBracketBudget_pos h₀ h1 hq.1))
  exact measure_good_shortRangeComparisonEnergyRemainder_max_gt_le_of_integrated p ℱ B hB hLaw hFresh (a := a) (b := b) (s₁ := (s₁:ℝ))
    h₀ h1 hq.1 hab hScale hVariance hC hM hThreshold hDiffMeas
    (fun t ht => hDiffAdapted t (hSubNN ht)) (fun t ht => hGradAdapted t (hSubNN ht))
    (fun t ht => hHessAdapted t (hSubNN ht)) hDriftMeas hAmplitudeMeas hParticleMeas good hGood hE hT
    (fun ω hω i => (hDiffCont ω hω i).mono hSub) (fun ω hω => (hDriftCont ω hω).mono hSub)
    (fun ω hω i => (hAmplitudeCont ω hω i).mono hSub) (fun ω hω i => (hParticleCont ω hω i).mono hSub)
    (fun ω hω t ht => hDiff ω hω t (hSub ht)) (fun ω hω t ht => hGrad ω hω t (hSub ht))
    (fun ω hω t ht => hMass ω hω t (hSub ht))

end LevyProbe
