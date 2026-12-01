module

public import Gaussian.ShortRangeGaussianGridBracketClip
public import Gaussian.ShortRangeGaussianGridContinuousTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A continuum maximal comparison-noise tail from its predictable Gaussian meshes. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

namespace LevyProbe

/-- `universalityperturbation2`: a deterministic upper bound on the
bracket on good paths gives a continuum Gaussian maximal tail. The
only approximation needed is convergence in probability at each fixed
time to the compensated comparison-energy remainder. -/
theorem measure_good_shortRangeGaussianRemainder_max_gt_le
    {Ω T ι : Type*} [MeasurableSpace Ω] [TopologicalSpace T] [SeparableSpace T] [Nonempty T] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : ℕ → Filtration ℕ (‹MeasurableSpace Ω›)) (variance : ℕ → ℕ → ℝ≥0)
    (coeff noise : ℕ → ℕ → Ω → ι → ℝ) (steps : ℕ → ℕ) (index : ℕ → T → ℕ)
    (hIndex : ∀ m t, index m t ≤ steps m)
    (hCoeff : ∀ m j, Measurable[ℱ m j] (coeff m j))
    (hNoise : ∀ m j, Measurable[ℱ m (j+1)] (noise m j))
    (hLaw : ∀ m j, HasLaw (noise m j) (Measure.pi fun _ : ι => gaussianReal 0 (variance m j)) P)
    (hFresh : ∀ m j, Indep (ℱ m j) (MeasurableSpace.comap (noise m j) inferInstance) P)
    (good : Set Ω) (envelope : ℕ → ℕ → ℝ) (hEnvelope : ∀ m j, 0 ≤ envelope m j)
    (hGood : ∀ m, ∀ ω ∈ good, ∀ j < steps m, (∑ i, (coeff m j ω i)^2) ≤ envelope m j)
    {V threshold : ℝ} (hV : 0 < V) (hThreshold : 0 < threshold)
    (hBudget : ∀ᶠ m in atTop, (∑ j ∈ Finset.range (steps m), (variance m j:ℝ)*envelope m j) ≤ V)
    (limit : Ω → T → ℝ) (hContinuous : ∀ ω ∈ good, Continuous (limit ω))
    (hApprox : ∀ t, Tendsto (fun m => P (good ∩ {ω | threshold/2 <
      |limit ω t-shortRangeGaussianGridSum (coeff m) (noise m) (index m t) ω|})) atTop (𝓝 0)) :
    P (good ∩ {ω | ∃ t, threshold < |limit ω t|}) ≤
      2*ENNReal.ofReal (Real.exp (-threshold^2/(8*V))) := by
  let A (m : ℕ) (ω : Ω) (t : T) := shortRangeGaussianGridSum (coeff m) (noise m) (index m t) ω
  apply measure_good_exists_gt_le_of_grid_approx P good limit A hContinuous hApprox
  filter_upwards [hBudget] with m hm
  have hClip := measure_good_shortRangeGaussianGrid_max_abs_ge_le (ℱ m) (variance m) (coeff m) (noise m)
    (steps m) (hCoeff m) (hNoise m) (hLaw m) (hFresh m) good (envelope m) (hEnvelope m) (hGood m)
    hV (by positivity : 0 < threshold/2) hm
  have hSub : good ∩ {ω | ∃ t, threshold/2 ≤ |A m ω t|} ⊆
      good ∩ {ω | ∃ j ≤ steps m, threshold/2 ≤ |shortRangeGaussianGridSum (coeff m) (noise m) j ω|} := by
    rintro ω ⟨hω,t,hLarge⟩
    exact ⟨hω,index m t,hIndex m t,hLarge⟩
  have hExp : -(threshold/2)^2/(2*V) = -threshold^2/(8*V) := by simp only [div_eq_mul_inv,mul_inv]; ring
  exact (measure_mono hSub).trans (hClip.trans_eq (by rw [hExp]))

end LevyProbe
