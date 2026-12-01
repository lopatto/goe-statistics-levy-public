module

public import Gaussian.ShortRangeGaussianGridLimit
public import Gaussian.ShortRangeBracketGrid
public import Gaussian.ShortRangeNormalizedItoEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The comparison-energy Itô remainder with its quantitative Gaussian bound. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace LevyProbe

variable {Ω ι : Type*} [Fintype ι]

/-- The coefficient of the Brownian increment in the normalized energy. -/
def shortRangeComparisonEnergyNoiseCoeff (scale brownianScale : ℝ)
    (diff grad : ℝ → Ω → ι → ℝ) (t : ℝ) (ω : Ω) (i : ι) : ℝ :=
  -2*scale*diff t ω i*grad t ω i*brownianScale

/-- The comparison energy after subtracting its accumulated drift. -/
def shortRangeComparisonEnergyRemainder (scale start : ℝ)
    (diff : ℝ → Ω → ι → ℝ) (drift : ℝ → Ω → ℝ) (ω : Ω) (time : ℝ) : ℝ :=
  scale*(∑ i, (diff time ω i)^2)-scale*(∑ i, (diff start ω i)^2)-(∫ t in start..time, drift t ω)

/-- The exact comparison noise coefficient obeys the positive-time
bracket envelope in LSY v4 (3.155). -/
theorem sum_shortRangeComparisonEnergyNoiseCoeff_sq_le
    (diff grad : ℝ → Ω → ι → ℝ) {scale brownianScale C s₀ s₁ t : ℝ} (ω : Ω)
    (hScale : 0 ≤ scale) (hVariance : brownianScale^2 = 2*scale) (hC : 0 ≤ C)
    (h₀ : 0 < s₀) (h₁ : 0 < s₁) (ht : s₁ ≤ t)
    (hDiff : ∀ i, |diff t ω i| ≤ C/(t+s₁))
    (hGrad : ∀ i, |grad t ω i| ≤ C/((t+s₁)*(t-s₁+s₀)))
    (hMass : scale*(∑ i, |grad t ω i|) ≤ C/(t-s₁+s₀)) :
    (∑ i, (shortRangeComparisonEnergyNoiseCoeff scale brownianScale diff grad t ω i)^2) ≤
      (8*scale^2*C^4)*shortRangeBracketEnvelope s₀ s₁ t := by
  have hp : 0 < t+s₁ := by linarith only [h₁,ht]
  have hq : 0 < t-s₁+s₀ := by linarith only [h₀,ht]
  have h := sum_shortRangeItoNoiseCoeff_sq_le (diff t ω) (grad t ω) hScale hVariance
    (div_nonneg hC hp.le) (div_nonneg hC (mul_nonneg hp.le hq.le)) hDiff hGrad hMass
  refine h.trans_eq ?_
  simp only [shortRangeBracketEnvelope,div_eq_mul_inv,mul_inv,mul_pow,← inv_pow]
  ring

/-- `universalityperturbation2`: the quantitative version of LSY v4
(3.115) at a fixed lower time. The centered-grid approximation is
stated as convergence in probability on the good event. The remaining
assumptions are the exact predictable Gaussian mesh and good-path
comparison norms. -/
theorem measure_good_shortRangeComparisonEnergyRemainder_max_gt_le
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s₀ s₁ a b scale brownianScale C threshold : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁)
    (ha : s₁ ≤ a) (hab : a ≤ b) (hScale : 0 < scale) (hVariance : brownianScale^2 = 2*scale)
    (hC : 0 < C) (hThreshold : 0 < threshold)
    (nodes : ℕ → ℕ → ℝ) (steps : ℕ → ℕ) (index : ℕ → Icc a b → ℕ)
    (hIndex : ∀ m t, index m t ≤ steps m) (hNodes : ∀ m, Monotone (nodes m))
    (hLeft : ∀ m, nodes m 0 = a) (hRight : ∀ m, nodes m (steps m) = b)
    (mesh : ℕ → ℝ) (hMesh : ∀ m j, j < steps m → nodes m (j+1)-nodes m j ≤ mesh m)
    (hMeshZero : Tendsto mesh atTop (𝓝 0))
    (ℱ : ℕ → Filtration ℕ (‹MeasurableSpace Ω›)) (variance : ℕ → ℕ → ℝ≥0)
    (noise : ℕ → ℕ → Ω → ι → ℝ) (hStep : ∀ m j, (variance m j:ℝ) = nodes m (j+1)-nodes m j)
    (hNoise : ∀ m j, Measurable[ℱ m (j+1)] (noise m j))
    (hLaw : ∀ m j, HasLaw (noise m j) (Measure.pi fun _ : ι => gaussianReal 0 (variance m j)) P)
    (hFresh : ∀ m j, Indep (ℱ m j) (MeasurableSpace.comap (noise m j) inferInstance) P)
    (good : Set Ω) (diff grad : ℝ → Ω → ι → ℝ) (drift : ℝ → Ω → ℝ)
    (hDiffMeas : ∀ m j, Measurable[ℱ m j] (diff (nodes m j)))
    (hGradMeas : ∀ m j, Measurable[ℱ m j] (grad (nodes m j)))
    (hDiffCont : ∀ ω ∈ good, ∀ i, ContinuousOn (fun t => diff t ω i) (Icc a b))
    (hDriftInt : ∀ ω ∈ good, IntervalIntegrable (fun t => drift t ω) volume a b)
    (hDiff : ∀ ω ∈ good, ∀ t ∈ Icc a b, ∀ i, |diff t ω i| ≤ C/(t+s₁))
    (hGrad : ∀ ω ∈ good, ∀ t ∈ Icc a b, ∀ i, |grad t ω i| ≤ C/((t+s₁)*(t-s₁+s₀)))
    (hMass : ∀ ω ∈ good, ∀ t ∈ Icc a b, scale*(∑ i, |grad t ω i|) ≤ C/(t-s₁+s₀))
    (hApprox : ∀ u : Icc a b, Tendsto (fun m => P (good ∩ {ω | threshold/2 <
      |shortRangeComparisonEnergyRemainder scale a diff drift ω u.val-
        shortRangeGaussianGridSum
          (fun j => shortRangeComparisonEnergyNoiseCoeff scale brownianScale diff grad (nodes m j))
          (noise m) (index m u) ω|})) atTop (𝓝 0)) :
    P (good ∩ {ω | ∃ u ∈ Icc a b, threshold < |shortRangeComparisonEnergyRemainder scale a diff drift ω u|}) ≤
      2*ENNReal.ofReal (Real.exp (-threshold^2/(16*((8*scale^2*C^4)*shortRangeBracketBudget s₀ s₁ a)))) := by
  let coeff (m j : ℕ) := shortRangeComparisonEnergyNoiseCoeff scale brownianScale diff grad (nodes m j)
  let K := 8*scale^2*C^4
  let V := shortRangeBracketBudget s₀ s₁ a
  let envelope (m j : ℕ) := K*shortRangeBracketEnvelope s₀ s₁ (nodes m j)
  let limit (ω : Ω) (u : Icc a b) := shortRangeComparisonEnergyRemainder scale a diff drift ω u.val
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  have hK : 0 < K := by dsimp only [K]; positivity
  have hV : 0 < V := shortRangeBracketBudget_pos h₀ h₁ ha
  have hCoeff (m j : ℕ) : Measurable[ℱ m j] (coeff m j) := by
    let _ : MeasurableSpace Ω := ℱ m j
    apply measurable_pi_iff.mpr
    intro i
    unfold coeff shortRangeComparisonEnergyNoiseCoeff
    exact ((((measurable_pi_apply i).comp (hDiffMeas m j)).const_mul (-2*scale)).mul
      ((measurable_pi_apply i).comp (hGradMeas m j))).mul_const brownianScale
  have hNode (m j : ℕ) : a ≤ nodes m j := by rw [← hLeft m]; exact hNodes m (Nat.zero_le j)
  have hEnvelope (m j : ℕ) : 0 ≤ envelope m j := by
    have hp : 0 < nodes m j+s₁ := by linarith only [h₁,ha,hNode m j]
    have hq : 0 < nodes m j-s₁+s₀ := by linarith only [h₀,ha,hNode m j]
    dsimp only [envelope,shortRangeBracketEnvelope]
    positivity
  have hGood (m : ℕ) (ω : Ω) (hω : ω ∈ good) (j : ℕ) (hj : j < steps m) :
      (∑ i, (coeff m j ω i)^2) ≤ envelope m j := by
    have hu : nodes m j ∈ Icc a b := ⟨hNode m j, (hRight m) ▸ hNodes m hj.le⟩
    exact sum_shortRangeComparisonEnergyNoiseCoeff_sq_le diff grad ω hScale.le hVariance hC.le h₀ h₁
      (ha.trans hu.1) (hDiff ω hω _ hu) (hGrad ω hω _ hu) (hMass ω hω _ hu)
  have hBudget : ∀ᶠ m in atTop,
      (∑ j ∈ Finset.range (steps m), (variance m j:ℝ)*envelope m j) ≤ 2*(K*V) := by
    filter_upwards [eventually_shortRangeBracketEnvelope_grid_le h₀ h₁ ha hab nodes steps hNodes hLeft hRight
      mesh hMesh hMeshZero] with m hm
    have h := mul_le_mul_of_nonneg_left hm hK.le
    convert h using 1
    · unfold envelope
      simp only [Finset.mul_sum,hStep]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  have hContinuous (ω : Ω) (hω : ω ∈ good) : Continuous (limit ω) := by
    have hInt := intervalIntegral.continuousOn_primitive_interval' (hDriftInt ω hω) (left_mem_uIcc : a ∈ uIcc a b)
    rw [uIcc_of_le hab] at hInt
    have hE : ContinuousOn (fun u => scale*(∑ i, (diff u ω i)^2)) (Icc a b) :=
      (continuousOn_finsetSum _ fun i _ => (hDiffCont ω hω i).pow 2).const_mul scale
    have hStart : ContinuousOn (fun _ : ℝ => scale*(∑ i, (diff a ω i)^2)) (Icc a b) :=
      continuousOn_const
    have hR := (hE.sub hStart).sub hInt
    exact hR.domRestrict
  have hTail := measure_good_shortRangeGaussianRemainder_max_gt_le ℱ variance coeff noise steps index hIndex
    hCoeff hNoise hLaw hFresh good envelope hEnvelope hGood (by positivity : 0 < 2*(K*V)) hThreshold
    hBudget limit hContinuous hApprox
  have hEq : {ω | ∃ u ∈ Icc a b, threshold < |shortRangeComparisonEnergyRemainder scale a diff drift ω u|} =
      {ω | ∃ u : Icc a b, threshold < |limit ω u|} := by
    ext ω
    exact ⟨fun ⟨u,hu,h⟩ => ⟨⟨u,hu⟩,h⟩,fun ⟨u,h⟩ => ⟨u.val,u.property,h⟩⟩
  rw [hEq]
  have hDenom : 8*(2*(K*V)) = 16*(K*V) := by ring
  simpa only [hDenom,K,V] using hTail

end LevyProbe
