module

public import Gaussian.ShortRangeGaussianGridMaximum

/-! Restricting the predictable bracket to its deterministic good-path envelope. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- `universalityperturbation2`: a deterministic left-node bracket
envelope need hold only on the good event. Predictably clipping a
coefficient that exceeds its envelope gives a global bracket bound
and preserves every prefix of the grid sum on that event. -/
theorem measure_good_shortRangeGaussianGrid_max_abs_ge_le {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ (‹MeasurableSpace Ω›)) (variance : ℕ → ℝ≥0) (coeff noise : ℕ → Ω → ι → ℝ)
    (m : ℕ) (hCoeff : ∀ j, Measurable[ℱ j] (coeff j)) (hNoise : ∀ j, Measurable[ℱ (j+1)] (noise j))
    (hLaw : ∀ j, HasLaw (noise j) (Measure.pi fun _ : ι => gaussianReal 0 (variance j)) P)
    (hFresh : ∀ j, Indep (ℱ j) (MeasurableSpace.comap (noise j) inferInstance) P)
    (good : Set Ω) (envelope : ℕ → ℝ) (hEnvelope : ∀ j, 0 ≤ envelope j)
    (hGood : ∀ ω ∈ good, ∀ j < m, (∑ i, (coeff j ω i)^2) ≤ envelope j)
    {V threshold : ℝ} (hV : 0 < V) (hThreshold : 0 < threshold)
    (hBudget : (∑ j ∈ Finset.range m, (variance j:ℝ)*envelope j) ≤ V) :
    P (good ∩ {ω | ∃ j ≤ m, threshold ≤ |shortRangeGaussianGridSum coeff noise j ω|}) ≤
      2*ENNReal.ofReal (Real.exp (-threshold^2/(2*V))) := by
  let active (j : ℕ) : Set Ω := {ω | (∑ i, (coeff j ω i)^2) ≤ envelope j}
  let clipped := shortRangeGaussianGridIndicatorCoeff active coeff
  have hActive (j : ℕ) : MeasurableSet[ℱ j] (active j) :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (hCoeff j)).pow_const 2)
      measurable_const
  have hClip (j : ℕ) : Measurable[ℱ j] (clipped j) := (hCoeff j).indicator (hActive j)
  have hBracket (ω : Ω) : shortRangeGaussianGridBracket variance clipped m ω ≤ V := by
    refine (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))).trans hBudget
    by_cases hω : ω ∈ active j
    · change (∑ i, (coeff j ω i)^2) ≤ envelope j at hω
      simpa only [clipped,shortRangeGaussianGridIndicatorCoeff,indicator_of_mem (show ω ∈ active j from hω)] using hω
    · simp only [clipped,shortRangeGaussianGridIndicatorCoeff,indicator_of_notMem hω,Pi.zero_apply,
        zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
      exact hEnvelope j
  have hEq (ω : Ω) (hω : ω ∈ good) (j : ℕ) (hj : j ≤ m) :
      shortRangeGaussianGridSum clipped noise j ω = shortRangeGaussianGridSum coeff noise j ω := by
    unfold shortRangeGaussianGridSum
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : ω ∈ active k := hGood ω hω k ((Finset.mem_range.mp hk).trans_le hj)
    simp only [clipped,shortRangeGaussianGridIndicatorCoeff,indicator_of_mem hk']
  have hSet : good ∩ {ω | ∃ j ≤ m, threshold ≤ |shortRangeGaussianGridSum coeff noise j ω|} ⊆
      {ω | ∃ j ≤ m, threshold ≤ |shortRangeGaussianGridSum clipped noise j ω|} := by
    rintro ω ⟨hω,j,hj,hValue⟩
    exact ⟨j,hj,(hEq ω hω j hj).symm ▸ hValue⟩
  exact (measure_mono hSet).trans
    (measure_shortRangeGaussianGrid_max_abs_ge_le ℱ variance clipped noise m hClip hNoise hLaw hFresh
      hV hThreshold hBracket)

end LevyProbe
