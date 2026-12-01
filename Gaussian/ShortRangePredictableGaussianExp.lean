module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

/-! Exact exponential centering for a predictable finite Gaussian increment. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- The compensated exponential for a linear Gaussian increment. -/
def shortRangeGaussianCompensatedExp (variance : ℝ≥0) (θ : ℝ) (a x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (θ*(∑ i, a i*x i) - (variance:ℝ)*θ^2/2*(∑ i, (a i)^2)))

/-- The compensated exponential of a deterministic linear form in an
independent centered Gaussian vector has expectation one. -/
theorem lintegral_shortRangeGaussianCompensatedExp_eq_one (variance : ℝ≥0) (θ : ℝ) (a : ι → ℝ) :
    (∫⁻ x, shortRangeGaussianCompensatedExp variance θ a x ∂(Measure.pi fun _ : ι => gaussianReal 0 variance)) = 1 := by
  let Q := (variance:ℝ)*θ^2/2*(∑ i, (a i)^2)
  let μ := Measure.pi fun _ : ι => gaussianReal 0 variance
  let X (i : ι) (x : ι → ℝ) := x i
  let Y (i : ι) (x : ι → ℝ) := a i*x i
  let D (x : ι → ℝ) := ∑ i, Y i x
  have hX : iIndepFun X μ := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hLaw (i : ι) : HasLaw (X i) (gaussianReal 0 variance) μ := by
    have h : MeasurePreserving (X i) μ (gaussianReal 0 variance) := measurePreserving_eval _ i
    exact ⟨h.measurable.aemeasurable,h.map_eq⟩
  have hY : iIndepFun Y μ := hX.comp (fun i u => a i*u) (fun i => measurable_const.mul measurable_id)
  have hXM (i : ι) : Measurable (X i) := measurable_pi_apply i
  have hYM (i : ι) : Measurable (Y i) := (hXM i).const_mul (a i)
  have hFn : D = ∑ i, Y i := by
    funext x
    simp only [D,Finset.sum_apply]
  have hMGFY (i : ι) : mgf (Y i) μ θ = Real.exp ((variance:ℝ)*(a i*θ)^2/2) := by
    rw [show Y i = fun x => a i*X i x from rfl,mgf_const_mul,mgf_gaussianReal (hLaw i),zero_mul,zero_add]
  have hMGF : mgf D μ θ = Real.exp Q := by
    rw [hFn, hY.mgf_sum hYM]
    simp_rw [hMGFY,← Real.exp_sum]
    apply congrArg Real.exp
    simp only [Q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hYI (i : ι) : Integrable (fun x => Real.exp (θ*Y i x)) μ := by
    have h := (hLaw i).integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := variance) (a i*θ))
    have hEq : (fun x : ι → ℝ => Real.exp (θ*Y i x)) = (fun y : ℝ => Real.exp ((a i*θ)*y)) ∘ X i := by
      funext x
      simp only [Function.comp_apply,Y,X]
      congr 1
      ring
    rwa [hEq]
  have hDI : Integrable (fun x => Real.exp (θ*D x)) μ := by
    rw [hFn]
    exact hY.integrable_exp_mul_sum hYM (fun i _ => hYI i)
  let g (x : ι → ℝ) := Real.exp (θ*D x-Q)
  have hg : Integrable g μ := by
    simpa only [g,Real.exp_sub] using hDI.div_const (Real.exp Q)
  change (∫⁻ x, ENNReal.ofReal (g x) ∂μ) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun x => (Real.exp_pos _).le)]
  simp_rw [g,Real.exp_sub]
  rw [integral_div,← mgf,hMGF,div_self (Real.exp_pos Q).ne',ENNReal.ofReal_one]

/-- A nonnegative test of the past may multiply the compensated
exponential. Independence factors the joint law before the Gaussian
integral is evaluated at the predictable coefficient. -/
theorem lintegral_predictable_shortRangeGaussianCompensatedExp_eq {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {B : Ω → ι → ℝ} {Z : Ω → S} {variance : ℝ≥0}
    (hB : HasLaw B (Measure.pi fun _ : ι => gaussianReal 0 variance) P)
    (hInd : IndepFun Z B P) (hZ : AEMeasurable Z P) (a : S → ι → ℝ) (A : S → ℝ≥0∞)
    (ha : ∀ i, Measurable (fun s => a s i)) (hA : Measurable A) (θ : ℝ) :
    (∫⁻ ω, A (Z ω) * shortRangeGaussianCompensatedExp variance θ (a (Z ω)) (B ω) ∂P) =
      ∫⁻ ω, A (Z ω) ∂P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let μ := Measure.pi fun _ : ι => gaussianReal 0 variance
  let F (p : S × (ι → ℝ)) := A p.1*shortRangeGaussianCompensatedExp variance θ (a p.1) p.2
  have hF : Measurable F := by
    unfold F shortRangeGaussianCompensatedExp
    refine (hA.comp measurable_fst).mul (Measurable.ennreal_ofReal (Measurable.exp ?_))
    refine ((Finset.measurable_sum _ (fun i _ => ((ha i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd))).const_mul θ).sub ?_
    exact (Finset.measurable_sum _ (fun i _ => ((ha i).comp measurable_fst).pow_const 2)).const_mul _
  rw [← lintegral_map' hF.aemeasurable (hZ.prodMk hB.aemeasurable),
    hInd.map_prod_eq_prod_map_map hZ hB.aemeasurable, hB.map_eq, lintegral_prod _ hF.aemeasurable]
  have hInner (s : S) : (∫⁻ x, F (s,x) ∂μ) = A s := by
    have hProfile : Measurable (fun x => shortRangeGaussianCompensatedExp variance θ (a s) x) := by
      unfold shortRangeGaussianCompensatedExp
      refine Measurable.ennreal_ofReal (Measurable.exp (((Finset.measurable_sum _ (fun i _ =>
        ((measurable_pi_apply i) : Measurable (fun x : ι → ℝ => x i)).const_mul (a s i))).const_mul θ).sub_const _))
    rw [show (fun x => F (s,x)) = fun x => A s * shortRangeGaussianCompensatedExp variance θ (a s) x from rfl,
      lintegral_const_mul (A s) hProfile,lintegral_shortRangeGaussianCompensatedExp_eq_one,mul_one]
  exact (lintegral_congr hInner).trans (lintegral_map' hA.aemeasurable hZ)

end LevyProbe
