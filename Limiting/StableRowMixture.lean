module

public import CanonicalDefinitions
public import Limiting.PositiveStable
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-! Gaussian scale mixture for symmetric stable rows and its squared-row Laplace law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real Topology BigOperators

namespace LevyProbe

/-- Rescaling the normalized positive stable law to the desired Laplace coefficient. -/
def mixtureScale (p κ : ℝ) : ℝ := (κ / Real.Gamma (1 - p)) ^ p⁻¹

theorem mixtureScale_pos {p κ : ℝ} (hp₁ : p < 1) (hκ : 0 < κ) : 0 < mixtureScale p κ :=
  Real.rpow_pos_of_pos (div_pos hκ (Real.Gamma_pos_of_pos (by linarith))) _

theorem gamma_mul_mixtureScale_rpow {p κ : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hκ : 0 < κ) : Real.Gamma (1 - p) * (mixtureScale p κ) ^ p = κ := by
  have hc : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  unfold mixtureScale
  rw [← Real.rpow_mul (div_nonneg hκ.le hc.le), inv_mul_cancel₀ hp.ne', Real.rpow_one, mul_div_cancel₀]
  exact hc.ne'

/-- A Gaussian coordinate scaled by the square root of a positive stable coordinate. -/
def stableGaussianSample (p κ : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.sqrt (2 * mixtureScale p κ * x.1) * x.2

private theorem measurable_stableGaussianSample (p κ : ℝ) : Measurable (stableGaussianSample p κ) := by
  unfold stableGaussianSample
  fun_prop

/-- The symmetric stable law produced from independent Gaussian and positive stable samples. -/
def stableGaussianMixture (p κ : ℝ) : Measure ℝ :=
  Measure.map (stableGaussianSample p κ) ((positiveStableMeasure p).prod (gaussianReal 0 1))

private theorem isProbabilityMeasure_stableGaussianMixture {p κ : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    IsProbabilityMeasure (stableGaussianMixture p κ) := by
  let : IsProbabilityMeasure (positiveStableMeasure p) := isProbabilityMeasure_positiveStableMeasure hp hp₁
  exact (Measure.isProbabilityMeasure_map_iff (measurable_stableGaussianSample p κ).aemeasurable).2 inferInstance

theorem rpow_sq_eq_abs_rpow (x p : ℝ) : (x ^ 2) ^ p = |x| ^ (2 * p) := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  norm_num

/-- The scale mixture has the manuscript's symmetric stable characteristic function. -/
theorem isStableLaw_stableGaussianMixture {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) :
    IsStableLaw α σ (stableGaussianMixture (α / 2) (σ ^ α)) := by
  let p := α / 2
  let κ := σ ^ α
  let μ := positiveStableMeasure p
  let ν := gaussianReal 0 1
  let a := mixtureScale p κ
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hκ : 0 < κ := Real.rpow_pos_of_pos hσ _
  have ha : 0 < a := mixtureScale_pos hp₁ hκ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  refine ⟨isProbabilityMeasure_stableGaussianMixture hp hp₁, ?_⟩
  intro t
  let f (x : ℝ) := Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  let F (x : ℝ × ℝ) := f (stableGaussianSample p κ x)
  have hFmeas : Measurable F := by unfold F f stableGaussianSample; fun_prop
  have hF : Integrable F (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' hFmeas.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by unfold F f; simp [Complex.norm_exp, Complex.mul_re]
  have hf : Measurable f := by unfold f; fun_prop
  change (∫ x, f x ∂stableGaussianMixture p κ) = _
  rw [stableGaussianMixture, integral_map (measurable_stableGaussianSample p κ).aemeasurable
    hf.aestronglyMeasurable]
  change (∫ x, F x ∂μ.prod ν) = _
  rw [integral_prod F hF]
  have hIn (l : ℝ) (hl : 0 ≤ l) : (∫ g : ℝ, F (l, g) ∂ν) =
      Complex.exp (-(((a * t ^ 2 : ℝ) : ℂ) * (l : ℂ))) := by
    let b := Real.sqrt (2 * a * l)
    have hb : b ^ 2 = 2 * a * l := Real.sq_sqrt (by positivity)
    have hG := charFun_gaussianReal (μ := (0 : ℝ)) (v := 1) (t * b)
    rw [charFun_apply_real] at hG
    have hFun (g : ℝ) : F (l, g) = Complex.exp (((t * b : ℝ) : ℂ) * (g : ℂ) * Complex.I) := by
      unfold F f stableGaussianSample
      change Complex.exp (Complex.I * (t : ℂ) * ((b * g : ℝ) : ℂ)) = _
      push_cast
      congr 1
      ring
    simp_rw [hFun]
    rw [hG]
    congr 1
    have hbC : (b : ℂ) ^ 2 = ((2 * a * l : ℝ) : ℂ) := by exact_mod_cast hb
    push_cast at hbC ⊢
    simp only [zero_mul, mul_zero, zero_sub, one_mul]
    rw [mul_pow, hbC]
    ring
  have hIntegral : (∫ l : ℝ, ∫ g : ℝ, F (l, g) ∂ν ∂μ) =
      ∫ l : ℝ, Complex.exp (-(((a * t ^ 2 : ℝ) : ℂ) * (l : ℂ))) ∂μ :=
    integral_congr_ae ((ae_nonneg_positiveStableMeasure hp hp₁).mono fun l hl => hIn l hl)
  rw [hIntegral, integral_cexp_neg_mul_positiveStableMeasure hp hp₁
    (q := ((a * t ^ 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; exact mul_nonneg ha.le (sq_nonneg _))]
  rw [← Complex.ofReal_cpow (mul_nonneg ha.le (sq_nonneg t)), ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  have hPow : Real.Gamma (1 - p) * a ^ p = κ := gamma_mul_mixtureScale_rpow hp hp₁ hκ
  have hαp : 2 * p = α := by dsimp [p]; ring
  rw [Real.mul_rpow ha.le (sq_nonneg _), neg_mul, ← mul_assoc, hPow, rpow_sq_eq_abs_rpow, hαp, neg_mul]
  rfl

/-- Nonnegative real scaling commutes with principal real powers. -/
theorem cpow_nonneg_real_mul {a : ℝ} (ha : 0 ≤ a) (q : ℂ) (p : ℝ) :
    (((a : ℂ) * q) ^ (p : ℂ)) = ((a ^ p : ℝ) : ℂ) * q ^ (p : ℂ) := by
  rw [Complex.mul_cpow, ← Complex.ofReal_cpow ha]
  simpa only [Complex.arg_ofReal_of_nonneg ha, zero_add] using q.arg_mem_Ioc

/-- The one-coordinate squared-entry Laplace transform, averaged over the Gaussian coordinate. -/
theorem integral_cexp_neg_square_stableGaussianMixture {p κ : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (hκ : 0 < κ) {q : ℂ} (hq : 0 ≤ q.re) :
    (∫ x : ℝ, Complex.exp (-(q * ((x ^ 2 : ℝ) : ℂ))) ∂stableGaussianMixture p κ) =
      ∫ g : ℝ, Complex.exp (-(κ : ℂ) * (((2 : ℝ) ^ p : ℝ) : ℂ) * q ^ (p : ℂ) *
        ((|g| ^ (2 * p) : ℝ) : ℂ)) ∂gaussianReal 0 1 := by
  let μ := positiveStableMeasure p
  let ν := gaussianReal 0 1
  let a := mixtureScale p κ
  have ha : 0 < a := mixtureScale_pos hp₁ hκ
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  let f (x : ℝ) := Complex.exp (-(q * ((x ^ 2 : ℝ) : ℂ)))
  let F (x : ℝ × ℝ) := f (stableGaussianSample p κ x)
  have hf : Measurable f := by unfold f; fun_prop
  have hFmeas : Measurable F := hf.comp (measurable_stableGaussianSample p κ)
  have hF : Integrable F (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' hFmeas.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      unfold F f
      rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hq (sq_nonneg _)
  change (∫ x, f x ∂stableGaussianMixture p κ) = _
  rw [stableGaussianMixture, integral_map (measurable_stableGaussianSample p κ).aemeasurable
    hf.aestronglyMeasurable]
  change (∫ x, F x ∂μ.prod ν) = _
  rw [integral_prod_symm F hF]
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  let b := 2 * a * g ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbq : 0 ≤ ((b : ℂ) * q).re := by rw [Complex.re_ofReal_mul]; positivity
  have hFg (l : ℝ) (hl : 0 ≤ l) : F (l, g) = Complex.exp (-(((b : ℂ) * q) * (l : ℂ))) := by
    unfold F f stableGaussianSample
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * mixtureScale p κ * l)]
    apply congrArg Complex.exp
    unfold b a
    push_cast
    ring
  rw [show (∫ l, F (l, g) ∂μ) = ∫ l : ℝ, Complex.exp (-(((b : ℂ) * q) * (l : ℂ))) ∂μ from
    integral_congr_ae ((ae_nonneg_positiveStableMeasure hp hp₁).mono fun l hl => hFg l hl),
    integral_cexp_neg_mul_positiveStableMeasure hp hp₁ hbq, cpow_nonneg_real_mul hb]
  have hbPow : Real.Gamma (1 - p) * b ^ p = κ * (2 : ℝ) ^ p * |g| ^ (2 * p) := by
    calc
      Real.Gamma (1 - p) * b ^ p =
          (Real.Gamma (1 - p) * a ^ p) * (2 : ℝ) ^ p * |g| ^ (2 * p) := by
        unfold b
        rw [Real.mul_rpow (by positivity : 0 ≤ 2 * a) (sq_nonneg g),
          Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) ha.le, rpow_sq_eq_abs_rpow]
        ring
      _ = _ := by rw [show Real.Gamma (1 - p) * a ^ p = κ from gamma_mul_mixtureScale_rpow hp hp₁ hκ]
  apply congrArg Complex.exp
  have hbPowC : (Real.Gamma (1 - p) : ℂ) * ((b ^ p : ℝ) : ℂ) =
      (κ : ℂ) * (((2 : ℝ) ^ p : ℝ) : ℂ) * ((|g| ^ (2 * p) : ℝ) : ℂ) := by
    exact_mod_cast hbPow
  rw [← mul_assoc, neg_mul, hbPowC]
  ring

/-- The Gaussian mixture agrees with any probability law specified by the symmetric stable
characteristic function. -/
theorem stableGaussianMixture_eq_of_isStableLaw {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    (hσ : 0 < σ) {μ : Measure ℝ} (hμ : IsStableLaw α σ μ) :
    stableGaussianMixture (α / 2) (σ ^ α) = μ := by
  have hMixture := isStableLaw_stableGaussianMixture hα hα₂ hσ
  let : IsProbabilityMeasure (stableGaussianMixture (α / 2) (σ ^ α)) := hMixture.1
  let : IsProbabilityMeasure μ := hμ.1
  apply Measure.ext_of_charFun
  funext t
  simp_rw [charFun_apply_real]
  have hMul (x : ℝ) : (t : ℂ) * (x : ℂ) * Complex.I = Complex.I * (t : ℂ) * (x : ℂ) := by ring
  simp_rw [hMul]
  rw [hMixture.2, hμ.2]

/-- `stablerowmixture`: for a frozen collection of right-half-plane coefficients, the stable
squared-row Laplace transform is an exact product Gaussian expectation. -/
theorem integral_cexp_neg_sum_square_stableRow {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) {μ : Measure ℝ}
    (hμ : IsStableLaw α σ μ) (A : ι → ℂ) (hA : ∀ j, 0 ≤ (A j).re) :
    (∫ x : ι → ℝ, Complex.exp (-∑ j, A j * ((x j ^ 2 : ℝ) : ℂ)) ∂Measure.pi (fun _ => μ)) =
      ∫ g : ι → ℝ, Complex.exp (-(σ ^ α : ℝ) * (((2 : ℝ) ^ (α / 2) : ℝ) : ℂ) *
        ∑ j, A j ^ ((α / 2 : ℝ) : ℂ) * ((|g j| ^ α : ℝ) : ℂ))
        ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  let p := α / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  let : IsProbabilityMeasure μ := hμ.1
  let c : ℂ := -(σ ^ α : ℝ) * (((2 : ℝ) ^ p : ℝ) : ℂ)
  have hSum (g : ι → ℝ) : c * ∑ j, A j ^ (p : ℂ) * ((|g j| ^ α : ℝ) : ℂ) =
      ∑ j, c * A j ^ (p : ℂ) * ((|g j| ^ α : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  change (∫ x : ι → ℝ, Complex.exp (-∑ j, A j * ((x j ^ 2 : ℝ) : ℂ)) ∂Measure.pi (fun _ => μ)) =
    ∫ g : ι → ℝ, Complex.exp (c * ∑ j, A j ^ (p : ℂ) * ((|g j| ^ α : ℝ) : ℂ))
      ∂Measure.pi (fun _ => gaussianReal 0 1)
  simp_rw [← Finset.sum_neg_distrib, hSum, Complex.exp_sum]
  let f (j : ι) (x : ℝ) := Complex.exp (-(A j * ((x ^ 2 : ℝ) : ℂ)))
  let h (j : ι) (g : ℝ) := Complex.exp (c * A j ^ (p : ℂ) * ((|g| ^ α : ℝ) : ℂ))
  change (∫ x : ι → ℝ, ∏ j, f j (x j) ∂Measure.pi (fun _ => μ)) =
    ∫ g : ι → ℝ, ∏ j, h j (g j) ∂Measure.pi (fun _ => gaussianReal 0 1)
  rw [integral_fintype_prod_eq_prod f, integral_fintype_prod_eq_prod h]
  apply Finset.prod_congr rfl
  intro j _
  rw [← stableGaussianMixture_eq_of_isStableLaw hα hα₂ hσ hμ]
  have hSingle := integral_cexp_neg_square_stableGaussianMixture hp hp₁ (Real.rpow_pos_of_pos hσ α) (hA j)
  have hαp : 2 * p = α := by dsimp [p]; ring
  simpa only [hαp, f, h, c] using hSingle

end LevyProbe
