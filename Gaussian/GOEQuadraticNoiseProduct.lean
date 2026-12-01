module

public import Gaussian.GOEQuadraticNoise

/-! Product-law moments of a centered quadratic Gaussian observation with state-dependent weights. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- The weighted centered squared-coordinate observation on one Gaussian product increment. -/
def weightedCenteredSquare {ι : Type*} [Fintype ι] (v : ι → NNReal) (c w : ι → ℝ) : ℝ :=
  ∑ q, c q * (w q ^ 2 - (v q : ℝ))

theorem weightedCenteredSquare_smul {ι : Type*} [Fintype ι]
    (v : ι → NNReal) (c w : ι → ℝ) (a : ℝ) :
    weightedCenteredSquare v (a • c) w = a * weightedCenteredSquare v c w := by
  rw [weightedCenteredSquare, weightedCenteredSquare, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_assoc a (c i) _

theorem measurable_weightedCenteredSquare {ι : Type*} [Fintype ι]
    {X : Type*} [MeasurableSpace X] (v : ι → NNReal)
    {c w : X → ι → ℝ} (hc : Measurable c) (hw : Measurable w) :
    Measurable (fun x => weightedCenteredSquare v (c x) (w x)) := by
  unfold weightedCenteredSquare
  refine Finset.measurable_sum _ fun q _ => ?_
  exact ((measurable_pi_apply q).comp hc).mul
    ((((measurable_pi_apply q).comp hw).pow_const 2).sub_const _)

/-- The fresh product gives mean zero and the exact nonnegative second moment even when weights
depend measurably on the state. -/
theorem weightedCenteredSquare_gaussianPi_prod_moments {ι : Type*} [Fintype ι]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (v : ι → NNReal) {c : X → ι → ℝ} (hc : Measurable c) :
    let ν := Measure.pi fun q => gaussianReal 0 (v q)
    let Q (p : X × (ι → ℝ)) := weightedCenteredSquare v (c p.1) p.2
    (∫ p, Q p ∂(μ.prod ν)) = 0 ∧
    (∫⁻ p, ENNReal.ofReal ((Q p)^2) ∂(μ.prod ν)) =
      ∫⁻ x, ENNReal.ofReal (∑ q, 2 * (c x q)^2 * (v q : ℝ)^2) ∂μ := by
  intro ν Q
  have hQ : Measurable Q := measurable_weightedCenteredSquare v (hc.comp measurable_fst) measurable_snd
  have hMean (x : X) : (∫ w, Q (x,w) ∂ν) = 0 := (weightedCenteredSquare_gaussianPi_moments v (c x)).2.1
  constructor
  · by_cases hint : Integrable Q (μ.prod ν)
    · rw [integral_prod Q hint]
      simp_rw [hMean, integral_zero]
    · exact integral_undef hint
  · rw [lintegral_prod _ ((hQ.pow_const 2).ennreal_ofReal).aemeasurable]
    apply lintegral_congr
    intro x
    have h := weightedCenteredSquare_gaussianPi_moments v (c x)
    have hSq : Integrable (fun w => (Q (x,w))^2) ν := h.1.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hSq (ae_of_all _ fun w => sq_nonneg (Q (x,w)))]
    exact congrArg ENNReal.ofReal h.2.2

end LevyProbe
