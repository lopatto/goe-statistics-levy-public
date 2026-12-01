module

public import Gaussian.GOEDysonCoefficients
import TauCeti.Probability.Distributions.Gaussian.Moments

/-! Centered squared-coordinate moments for the real GOE perturbation expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- Time scaling preserves the independent Gaussian upper-coordinate product. -/
theorem map_scaled_goe_eq_pi {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    (goe n).map (fun w : UpperEntries n => Real.sqrt s • w) =
      Measure.pi (fun q : UpperIndex n => gaussianReal 0
        (s * ((if q.val.1 = q.val.2 then 2 else 1) / (n : ℝ))).toNNReal) := by
  let c := Real.sqrt s
  let f (_q : UpperIndex n) (z : ℝ) := c * z
  let v (q : UpperIndex n) : NNReal :=
    ⟨(if q.val.1 = q.val.2 then 2 else 1) / (n : ℝ), by positivity⟩
  let μ (q : UpperIndex n) := gaussianReal 0 (v q)
  have hf (q : UpperIndex n) : Measurable (f q) := by unfold f; fun_prop
  let _ : ∀ q, IsProbabilityMeasure ((μ q).map (f q)) := fun q =>
    (Measure.isProbabilityMeasure_map_iff (hf q).aemeasurable).2
      (ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _)
  change (Measure.pi μ).map (fun w q => f q (w q)) = _
  rw [Measure.pi_map_pi (fun q => (hf q).aemeasurable)]
  apply congrArg Measure.pi
  funext q
  change (gaussianReal 0 (v q)).map (c * ·) = _
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  change c^2 * (v q : ℝ) = _
  rw [Real.sq_sqrt hs, Real.coe_toNNReal _ (by positivity)]
  rfl

/-- A scaled upper coordinate is centered Gaussian with exact time-scaled GOE variance. -/
theorem map_scaled_goe_coordinate {n : ℕ} (q : UpperIndex n) {s : ℝ} (hs : 0 ≤ s) :
    ((goe n).map (fun w : UpperEntries n => Real.sqrt s • w)).map (fun w => w q) =
      gaussianReal 0 (s * ((if q.val.1 = q.val.2 then 2 else 1) / (n : ℝ))).toNNReal := by
  rw [map_scaled_goe_eq_pi hs]
  exact (measurePreserving_eval _ q).map_eq

/-- If Z is centered real Gaussian with variance v, then Z²-v is centered and
has second moment 2v². -/
theorem centeredSquare_gaussianReal_moments (v : NNReal) :
    MemLp (fun z : ℝ => z^2 - (v : ℝ)) 2 (gaussianReal 0 v) ∧
    (∫ z : ℝ, (z^2 - (v : ℝ)) ∂gaussianReal 0 v) = 0 ∧
    (∫ z : ℝ, (z^2 - (v : ℝ))^2 ∂gaussianReal 0 v) = 2 * (v : ℝ)^2 := by
  have h₂ : Integrable (fun z : ℝ => z^2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have h₄ : Integrable (fun z : ℝ => z^4) (gaussianReal 0 v) := by
    have h : Integrable (fun z : ℝ => ‖z‖^4) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow'
    have hNorm (z : ℝ) : ‖z‖^4 = z^4 := by
      rw [Real.norm_eq_abs, pow_abs, abs_of_nonneg (Even.pow_nonneg (by decide : Even 4) z)]
    simpa only [hNorm] using h
  have h₄' : (∫ z : ℝ, z^4 ∂gaussianReal 0 v) = 3 * (v : ℝ)^2 := by
    simpa only [sub_zero] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  have hsquare : (fun z : ℝ => (z^2 - (v : ℝ))^2) =
      fun z => z^4 - 2 * (v : ℝ) * z^2 + (v : ℝ)^2 := by
    funext z
    ring
  have hTerm : Integrable (fun z : ℝ => z^4 - 2 * (v : ℝ) * z^2) (gaussianReal 0 v) :=
    h₄.sub (h₂.const_mul _)
  have hS : Integrable (fun z : ℝ => (z^2 - (v : ℝ))^2) (gaussianReal 0 v) := by
    rw [hsquare]
    exact hTerm.add (integrable_const _)
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).2 hS, ?_, ?_⟩
  · rw [integral_sub h₂ (integrable_const _), integral_sq_gaussianReal_zero_mean]
    simp
  · rw [hsquare, integral_add hTerm (integrable_const _),
      integral_sub h₄ (h₂.const_mul _), integral_const_mul, h₄',
      integral_sq_gaussianReal_zero_mean]
    simp only [integral_const, probReal_univ, one_smul]
    ring

/-- Exact mean and second moment for a weighted sum of centered Gaussian coordinate squares. -/
theorem weightedCenteredSquare_gaussianPi_moments {ι : Type*} [Fintype ι]
    (v : ι → NNReal) (c : ι → ℝ) :
    let μ := Measure.pi fun q => gaussianReal 0 (v q)
    let Q (w : ι → ℝ) := ∑ q, c q * (w q ^ 2 - (v q : ℝ))
    MemLp Q 2 μ ∧ (∫ w, Q w ∂μ) = 0 ∧
      (∫ w, (Q w)^2 ∂μ) = ∑ q, 2 * (c q)^2 * (v q : ℝ)^2 := by
  intro μ Q
  let ν (q : ι) := gaussianReal 0 (v q)
  let X (q : ι) (z : ℝ) := z^2 - (v q : ℝ)
  let Y (q : ι) (z : ℝ) := c q * X q z
  let _ : ∀ q, IsProbabilityMeasure (ν q) :=
    fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hX (q : ι) : MemLp (X q) 2 (ν q) := (centeredSquare_gaussianReal_moments (v q)).1
  have hY (q : ι) : MemLp (Y q) 2 (ν q) := (hX q).const_mul _
  have hEval (q : ι) : MeasurePreserving (fun w : ι → ℝ => w q) μ (ν q) :=
    measurePreserving_eval ν q
  have hYpi (q : ι) : MemLp (fun w : ι → ℝ => Y q (w q)) 2 μ :=
    (hY q).comp_measurePreserving (hEval q)
  have hYmean (q : ι) : (∫ z, Y q z ∂ν q) = 0 := by
    change (∫ z, c q * X q z ∂ν q) = 0
    rw [integral_const_mul, (centeredSquare_gaussianReal_moments (v q)).2.1, mul_zero]
  have hVar (q : ι) : variance (Y q) (ν q) = 2 * (c q)^2 * (v q : ℝ)^2 := by
    change variance (fun z => c q * X q z) (ν q) = _
    rw [variance_const_mul, variance_of_integral_eq_zero (hX q).aemeasurable
      (centeredSquare_gaussianReal_moments (v q)).2.1,
      (centeredSquare_gaussianReal_moments (v q)).2.2]
    ring
  have hQ : MemLp Q 2 μ := memLp_finsetSum _ (fun q _ => hYpi q)
  have hMean : (∫ w, Q w ∂μ) = 0 := by
    change (∫ w, ∑ q, Y q (w q) ∂μ) = 0
    rw [integral_finsetSum _ (fun q _ => (hYpi q).integrable (by norm_num))]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    rw [← integral_map (hEval q).measurable.aemeasurable, (hEval q).map_eq, hYmean]
    rw [(hEval q).map_eq]
    exact (hY q).aestronglyMeasurable
  refine ⟨hQ, hMean, ?_⟩
  have h := variance_sum_pi (μ := ν) hY
  have hQeq : Q = ∑ q, (fun w : ι → ℝ => Y q (w q)) := by
    funext w
    simp only [Q, Y, X, Finset.sum_apply]
  rw [← hQeq] at h
  change variance Q μ = ∑ q, variance (Y q) (ν q) at h
  rw [variance_of_integral_eq_zero hQ.aemeasurable hMean] at h
  simpa only [hVar] using h

end LevyProbe
