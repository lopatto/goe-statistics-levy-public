module

public import Gaussian.ShortRangePredictableGaussianExp
public import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Ring

/-! The compensated exponential along an adapted grid of Gaussian increments. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

variable {Ω ι : Type*} [Fintype ι]

/-- The linear noise accumulated up to the given mesh point. -/
def shortRangeGaussianGridSum (coeff noise : ℕ → Ω → ι → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range m, ∑ i, coeff j ω i*noise j ω i

/-- The sampled bracket of the accumulated linear noise. -/
def shortRangeGaussianGridBracket (variance : ℕ → ℝ≥0) (coeff : ℕ → Ω → ι → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range m, (variance j:ℝ)*∑ i, (coeff j ω i)^2

/-- The compensated exponential of the grid sum and its sampled bracket. -/
def shortRangeGaussianGridExp (variance : ℕ → ℝ≥0) (coeff noise : ℕ → Ω → ι → ℝ)
    (θ : ℝ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ*shortRangeGaussianGridSum coeff noise m ω -
    θ^2/2*shortRangeGaussianGridBracket variance coeff m ω))

theorem shortRangeGaussianGridExp_succ (variance : ℕ → ℝ≥0) (coeff noise : ℕ → Ω → ι → ℝ)
    (θ : ℝ) (m : ℕ) (ω : Ω) :
    shortRangeGaussianGridExp variance coeff noise θ (m+1) ω =
      shortRangeGaussianGridExp variance coeff noise θ m ω *
        shortRangeGaussianCompensatedExp (variance m) θ (coeff m ω) (noise m ω) := by
  unfold shortRangeGaussianGridExp shortRangeGaussianGridSum shortRangeGaussianGridBracket shortRangeGaussianCompensatedExp
  simp only [Finset.sum_range_succ]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  congr 2
  ring

variable [MeasurableSpace Ω]

theorem measurable_shortRangeGaussianGridSum {ℱ : Filtration ℕ (‹MeasurableSpace Ω›)}
    (coeff noise : ℕ → Ω → ι → ℝ) (m : ℕ)
    (hCoeff : ∀ j < m, Measurable[ℱ j] (coeff j)) (hNoise : ∀ j < m, Measurable[ℱ (j+1)] (noise j)) :
    Measurable[ℱ m] (shortRangeGaussianGridSum coeff noise m) := by
  unfold shortRangeGaussianGridSum
  refine Finset.measurable_sum _ fun j hj => Finset.measurable_sum _ fun i _ => ?_
  have h := Finset.mem_range.mp hj
  exact ((measurable_pi_apply i).comp ((hCoeff j h).mono (ℱ.mono h.le) le_rfl)).mul
    ((measurable_pi_apply i).comp ((hNoise j h).mono (ℱ.mono (Nat.succ_le_of_lt h)) le_rfl))

theorem measurable_shortRangeGaussianGridBracket {ℱ : Filtration ℕ (‹MeasurableSpace Ω›)}
    (variance : ℕ → ℝ≥0) (coeff : ℕ → Ω → ι → ℝ) (m : ℕ)
    (hCoeff : ∀ j < m, Measurable[ℱ j] (coeff j)) :
    Measurable[ℱ m] (shortRangeGaussianGridBracket variance coeff m) := by
  unfold shortRangeGaussianGridBracket
  refine Finset.measurable_sum _ fun j hj => (Finset.measurable_sum _ fun i _ => ?_).const_mul (variance j:ℝ)
  have h := Finset.mem_range.mp hj
  exact ((measurable_pi_apply i).comp ((hCoeff j h).mono (ℱ.mono h.le) le_rfl)).pow_const 2

theorem measurable_shortRangeGaussianGridExp {ℱ : Filtration ℕ (‹MeasurableSpace Ω›)}
    (variance : ℕ → ℝ≥0) (coeff noise : ℕ → Ω → ι → ℝ) (θ : ℝ) (m : ℕ)
    (hCoeff : ∀ j < m, Measurable[ℱ j] (coeff j)) (hNoise : ∀ j < m, Measurable[ℱ (j+1)] (noise j)) :
    Measurable[ℱ m] (shortRangeGaussianGridExp variance coeff noise θ m) :=
  (( (measurable_shortRangeGaussianGridSum coeff noise m hCoeff hNoise).const_mul θ).sub
    ((measurable_shortRangeGaussianGridBracket variance coeff m hCoeff).const_mul (θ^2/2))).exp.ennreal_ofReal

/-- `universalityperturbation2`: the grid compensated exponential has
unit expectation. The coefficient at a left node may depend on its
entire preceding filtration. -/
theorem lintegral_shortRangeGaussianGridExp_eq_one {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ (‹MeasurableSpace Ω›)) (variance : ℕ → ℝ≥0) (coeff noise : ℕ → Ω → ι → ℝ)
    (θ : ℝ) (m : ℕ) (hCoeff : ∀ j, Measurable[ℱ j] (coeff j)) (hNoise : ∀ j, Measurable[ℱ (j+1)] (noise j))
    (hLaw : ∀ j, HasLaw (noise j) (Measure.pi fun _ : ι => gaussianReal 0 (variance j)) P)
    (hFresh : ∀ j, Indep (ℱ j) (MeasurableSpace.comap (noise j) inferInstance) P) :
    (∫⁻ ω, shortRangeGaussianGridExp variance coeff noise θ m ω ∂P) = 1 := by
  induction m with
  | zero => simp [shortRangeGaussianGridExp,shortRangeGaussianGridSum,shortRangeGaussianGridBracket]
  | succ m ih =>
    let old := shortRangeGaussianGridExp variance coeff noise θ m
    let Z (ω : Ω) := (coeff m ω,old ω)
    have hOld : Measurable[ℱ m] old := measurable_shortRangeGaussianGridExp variance coeff noise θ m
      (fun j _ => hCoeff j) (fun j _ => hNoise j)
    have hZ : Measurable[ℱ m] Z := (hCoeff m).prodMk hOld
    have hInd : IndepFun Z (noise m) P := by
      change Indep (MeasurableSpace.comap Z inferInstance) (MeasurableSpace.comap (noise m) inferInstance) P
      exact indep_of_indep_of_le_left (hFresh m) (measurable_iff_comap_le.mp hZ)
    have hEq := lintegral_predictable_shortRangeGaussianCompensatedExp_eq (hLaw m) hInd
      (hZ.mono (ℱ.le m) le_rfl).aemeasurable Prod.fst Prod.snd
      (fun i => (measurable_pi_apply i).comp measurable_fst) measurable_snd θ
    simp only [Z] at hEq
    simp_rw [shortRangeGaussianGridExp_succ]
    exact hEq.trans ih

end LevyProbe
