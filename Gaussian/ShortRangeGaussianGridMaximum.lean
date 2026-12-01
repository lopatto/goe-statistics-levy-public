module

public import Gaussian.ShortRangeGaussianGridChernoff
import Mathlib.Tactic.Positivity

/-! A maximal bound for predictable Gaussian noise on a finite time grid. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

variable {Ω ι : Type*} [Fintype ι]

/-- Predictably keeping a coefficient only on its active left-node event. -/
def shortRangeGaussianGridIndicatorCoeff (active : ℕ → Set Ω) (coeff : ℕ → Ω → ι → ℝ)
    (j : ℕ) : Ω → ι → ℝ :=
  (active j).indicator (coeff j)

theorem shortRangeGaussianGridBracket_indicator_le (variance : ℕ → ℝ≥0)
    (coeff : ℕ → Ω → ι → ℝ) (active : ℕ → Set Ω) (m : ℕ) (ω : Ω) :
    shortRangeGaussianGridBracket variance (shortRangeGaussianGridIndicatorCoeff active coeff) m ω ≤
      shortRangeGaussianGridBracket variance coeff m ω := by
  unfold shortRangeGaussianGridBracket
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  by_cases hj : ω ∈ active j
  · rw [shortRangeGaussianGridIndicatorCoeff,indicator_of_mem hj]
  · rw [shortRangeGaussianGridIndicatorCoeff,indicator_of_notMem hj]
    simp only [Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- A coefficient is still active exactly when every past grid sum
has stayed below the absolute-value threshold. -/
def shortRangeGaussianGridBelow (coeff noise : ℕ → Ω → ι → ℝ) (threshold : ℝ) (j : ℕ) : Set Ω :=
  {ω | ∀ k ≤ j, |shortRangeGaussianGridSum coeff noise k ω| < threshold}

theorem shortRangeGaussianGridSum_indicator_eq_first_crossing
    (coeff noise : ℕ → Ω → ι → ℝ) (threshold : ℝ) (m : ℕ) (ω : Ω)
    (hCross : ∃ j ≤ m, threshold ≤ |shortRangeGaussianGridSum coeff noise j ω|) :
    ∃ j ≤ m, threshold ≤ |shortRangeGaussianGridSum coeff noise j ω| ∧
      shortRangeGaussianGridSum (shortRangeGaussianGridIndicatorCoeff
        (shortRangeGaussianGridBelow coeff noise threshold) coeff) noise m ω =
        shortRangeGaussianGridSum coeff noise j ω := by
  classical
  let j := Nat.find hCross
  have hJ : j ≤ m ∧ threshold ≤ |shortRangeGaussianGridSum coeff noise j ω| := Nat.find_spec hCross
  let A := shortRangeGaussianGridBelow coeff noise threshold
  have hOn (k : ℕ) (hk : k < j) : ω ∈ A k := by
    intro l hl
    apply lt_of_not_ge
    intro h
    exact Nat.find_min hCross (hl.trans_lt hk) ⟨hl.trans (hk.le.trans hJ.1),h⟩
  have hOff (k : ℕ) (hk : j ≤ k) : ω ∉ A k := fun h => (not_lt_of_ge hJ.2) (h j hk)
  refine ⟨j,hJ.1,hJ.2,?_⟩
  unfold shortRangeGaussianGridSum
  trans ∑ k ∈ Finset.range j, ∑ i, shortRangeGaussianGridIndicatorCoeff A coeff k ω i * noise k ω i
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr hJ.1)
    intro k _ hk
    have hk' : j ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    simp only [shortRangeGaussianGridIndicatorCoeff,indicator_of_notMem (hOff k hk'),Pi.zero_apply,zero_mul,
      Finset.sum_const_zero]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [shortRangeGaussianGridIndicatorCoeff,indicator_of_mem (hOn k (Finset.mem_range.mp hk))]

variable [MeasurableSpace Ω]

theorem measurableSet_shortRangeGaussianGridBelow {ℱ : Filtration ℕ (‹MeasurableSpace Ω›)}
    (coeff noise : ℕ → Ω → ι → ℝ) (threshold : ℝ) (j : ℕ)
    (hCoeff : ∀ l < j, Measurable[ℱ l] (coeff l)) (hNoise : ∀ l < j, Measurable[ℱ (l+1)] (noise l)) :
    MeasurableSet[ℱ j] (shortRangeGaussianGridBelow coeff noise threshold j) := by
  have hEq : shortRangeGaussianGridBelow coeff noise threshold j = ⋂ k : Fin (j+1),
      {ω | |shortRangeGaussianGridSum coeff noise k.val ω| < threshold} := by
    ext ω
    simp only [shortRangeGaussianGridBelow,mem_iInter,mem_ofPred_eq]
    exact ⟨fun H k => H k.val (Nat.le_of_lt_succ k.isLt),
      fun H k hk => H ⟨k,Nat.lt_succ_of_le hk⟩⟩
  rw [hEq]
  refine MeasurableSet.iInter fun k => measurableSet_lt ?_ measurable_const
  have hk : k.val ≤ j := Nat.le_of_lt_succ k.isLt
  have hS := measurable_shortRangeGaussianGridSum coeff noise k.val
    (fun l hl => hCoeff l (hl.trans_le hk)) (fun l hl => hNoise l (hl.trans_le hk))
  exact continuous_abs.measurable.comp (hS.mono (ℱ.mono hk) le_rfl)

/-- `universalityperturbation2`: the Gaussian tail holds for the maximum
absolute noise over all observation nodes. Stopping uses the previous
observations, so the coefficients of the stopped sum stay predictable. -/
theorem measure_shortRangeGaussianGrid_max_abs_ge_le {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ (‹MeasurableSpace Ω›)) (variance : ℕ → ℝ≥0) (coeff noise : ℕ → Ω → ι → ℝ)
    (m : ℕ) (hCoeff : ∀ j, Measurable[ℱ j] (coeff j)) (hNoise : ∀ j, Measurable[ℱ (j+1)] (noise j))
    (hLaw : ∀ j, HasLaw (noise j) (Measure.pi fun _ : ι => gaussianReal 0 (variance j)) P)
    (hFresh : ∀ j, Indep (ℱ j) (MeasurableSpace.comap (noise j) inferInstance) P)
    {V threshold : ℝ} (hV : 0 < V) (hThreshold : 0 < threshold)
    (hBracket : ∀ ω, shortRangeGaussianGridBracket variance coeff m ω ≤ V) :
    P {ω | ∃ j ≤ m, threshold ≤ |shortRangeGaussianGridSum coeff noise j ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-threshold^2/(2*V))) := by
  let active := shortRangeGaussianGridBelow coeff noise threshold
  let stopped := shortRangeGaussianGridIndicatorCoeff active coeff
  have hM (j : ℕ) : Measurable[ℱ j] (stopped j) :=
    (hCoeff j).indicator (measurableSet_shortRangeGaussianGridBelow coeff noise threshold j
      (fun k _ => hCoeff k) (fun k _ => hNoise k))
  have hB (ω : Ω) : shortRangeGaussianGridBracket variance stopped m ω ≤ V :=
    (shortRangeGaussianGridBracket_indicator_le variance coeff active m ω).trans (hBracket ω)
  refine (measure_mono (t := {ω | threshold ≤ |shortRangeGaussianGridSum stopped noise m ω|}) ?_).trans
    (measure_shortRangeGaussianGrid_abs_ge_le ℱ variance stopped noise m hM hNoise hLaw hFresh hV hThreshold hB)
  intro ω hω
  obtain ⟨j,_,hJ,hEq⟩ := shortRangeGaussianGridSum_indicator_eq_first_crossing coeff noise threshold m ω hω
  show threshold ≤ |shortRangeGaussianGridSum stopped noise m ω|
  rw [show shortRangeGaussianGridSum stopped noise m ω = shortRangeGaussianGridSum coeff noise j ω from hEq]
  exact hJ

end LevyProbe
