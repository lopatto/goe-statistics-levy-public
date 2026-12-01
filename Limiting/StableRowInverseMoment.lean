module

public import Limiting.StableRowLaplace
public import Limiting.InverseMomentTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! Scalar inverse-power identities for a stable row with its minor held fixed. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- The shifted stable diagonal quadratic form for a frozen minor. -/
def stableRowDenominator {ι : Type*} [Fintype ι] (z : ℂ) (A : ι → ℂ) (x : ι → ℝ) : ℂ :=
  -Complex.I * z + ∑ j, A j * ((x j ^ 2 : ℝ) : ℂ)

theorem measurable_stableRowDenominator {ι : Type*} [Fintype ι] (z : ℂ) (A : ι → ℂ) :
    Measurable (stableRowDenominator z A) := by
  unfold stableRowDenominator
  fun_prop

theorem im_le_stableRowDenominator_re {ι : Type*} [Fintype ι] (z : ℂ)
    {A : ι → ℂ} (hA : ∀ j, 0 ≤ (A j).re) (x : ι → ℝ) : z.im ≤ (stableRowDenominator z A x).re := by
  unfold stableRowDenominator
  rw [Complex.add_re, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  apply le_add_of_nonneg_right
  show 0 ≤ Complex.reCLM (∑ j, A j * ((x j ^ 2 : ℝ) : ℂ))
  rw [map_sum]
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ (A j * ((x j ^ 2 : ℝ) : ℂ)).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (hA j) (sq_nonneg _)

/-- Normalize the Gaussian exponent to the coefficient convention in `laplaceIntegrand`. -/
def stableRowLaplaceInput {ι : Type*} [Fintype ι] (α σ : ℝ) (N : ℕ)
    (A : ι → ℂ) (g : ι → ℝ) : ℂ := stableRowGaussianArgument α σ N A g / (Real.Gamma (1 - α / 2) : ℂ)

private theorem re_nonneg_cpow_of_re_nonneg {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ (w ^ (p : ℂ)).re := by
  have hAngle : |w.arg * p| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg hp]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp₁).trans
      (Complex.abs_arg_le_pi_div_two_iff.mpr hw)
  rw [Complex.cpow_ofReal_re]
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.cos_nonneg_of_mem_Icc (abs_le.mp hAngle))

theorem re_nonneg_stableRowGaussianArgument {ι : Type*} [Fintype ι] {α σ : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) (N : ℕ) {A : ι → ℂ} (hA : ∀ j, 0 ≤ (A j).re)
    (g : ι → ℝ) : 0 ≤ (stableRowGaussianArgument α σ N A g).re := by
  unfold stableRowGaussianArgument
  rw [Complex.re_ofReal_mul]
  apply mul_nonneg (by positivity)
  show 0 ≤ Complex.reCLM (∑ j, A j ^ ((α / 2 : ℝ) : ℂ) * ((|g j| ^ α : ℝ) : ℂ))
  rw [map_sum]
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ (A j ^ ((α / 2 : ℝ) : ℂ) * ((|g j| ^ α : ℝ) : ℂ)).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (re_nonneg_cpow_of_re_nonneg (by linarith) (by linarith) (hA j))
    (Real.rpow_nonneg (abs_nonneg _) _)

theorem re_nonneg_stableRowLaplaceInput {ι : Type*} [Fintype ι] {α σ : ℝ}
    (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) (N : ℕ) {A : ι → ℂ} (hA : ∀ j, 0 ≤ (A j).re)
    (g : ι → ℝ) : 0 ≤ (stableRowLaplaceInput α σ N A g).re := by
  unfold stableRowLaplaceInput
  rw [Complex.div_ofReal_re]
  exact div_nonneg (re_nonneg_stableRowGaussianArgument hα hα₂ hσ N hA g)
    (Real.Gamma_pos_of_pos (by linarith)).le

/-- `xigamma`, `momentsi`: the stable-row inverse moment is the Gaussian expectation of the
corresponding scalar Laplace integral. -/
theorem integral_inversePower_scaledStableRow {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) {μ : Measure ℝ}
    (hμ : IsStableLaw α σ μ) {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (A : ι → ℂ) (hA : ∀ j, 0 ≤ (A j).re) {q : ℝ} (hq : 0 < q) :
    (∫ x : ι → ℝ, stableRowDenominator z A x ^ ((-q : ℝ) : ℂ)
      ∂Measure.pi (fun _ => scaledStableMarginal α N μ)) =
        (Real.Gamma q : ℂ)⁻¹ * ∫ g : ι → ℝ,
          laplaceMoment (α / 2) (q - 1) z (stableRowLaplaceInput α σ N A g)
            ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  let p := α / 2
  let P := Measure.pi (fun _ : ι => scaledStableMarginal α N μ)
  let G := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let D := stableRowDenominator z A
  let W := stableRowLaplaceInput α σ N A
  let : IsProbabilityMeasure μ := hμ.1
  have hScale : Measurable (fun x : ℝ => (N : ℝ) ^ (-1 / α) * x) := by fun_prop
  let : IsProbabilityMeasure (scaledStableMarginal α N μ) :=
    (Measure.isProbabilityMeasure_map_iff hScale.aemeasurable).mpr hμ.1
  let : IsProbabilityMeasure P := inferInstance
  let : IsProbabilityMeasure G := inferInstance
  have hD : Measurable D := measurable_stableRowDenominator z A
  have hW : Measurable W := by
    unfold W stableRowLaplaceInput stableRowGaussianArgument
    fun_prop
  have hRe (x : ι → ℝ) : z.im ≤ (D x).re := im_le_stableRowDenominator_re z hA x
  rw [integral_inversePower_eq_gammaLaplace hD hz hq (ae_of_all _ hRe)]
  have hp₁ : p < 1 := by dsimp [p]; linarith
  have hΓ : 0 < Real.Gamma (1 - p) := Real.Gamma_pos_of_pos (by linarith)
  have hInner (t : ℝ) (ht : 0 < t) :
      (∫ x, Complex.exp (-(D x * (t : ℂ))) ∂P) = ∫ g, laplaceIntegrand p z (W g) t ∂G := by
    have hRw (x : ι → ℝ) : Complex.exp (-(D x * (t : ℂ))) =
        Complex.exp (Complex.I * (t : ℂ) * z) *
          Complex.exp (-(t : ℂ) * ∑ j, A j * ((x j ^ 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      apply congrArg Complex.exp
      unfold D stableRowDenominator
      ring
    simp_rw [hRw, integral_const_mul]
    rw [integral_cexp_neg_scaledStableRow hα hα₂ hσ hμ hN ht.le A hA, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun g => ?_)
    unfold laplaceIntegrand W stableRowLaplaceInput
    change Complex.exp (Complex.I * (t : ℂ) * z) *
        Complex.exp (-((t ^ p : ℝ) : ℂ) * stableRowGaussianArgument α σ N A g) = _
    congr 1
    apply congrArg Complex.exp
    let γ : ℂ := Real.Gamma (1 - p)
    let r : ℂ := (t ^ p : ℝ)
    let a := stableRowGaussianArgument α σ N A g
    change -r * a = -((Real.Gamma (1 - p) * t ^ p : ℝ) : ℂ) * (a / γ)
    rw [Complex.ofReal_mul]
    change -r * a = -(γ * r) * (a / γ)
    have hγ : γ ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ.ne'
    field_simp [hγ]
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F (g : ι → ℝ) (t : ℝ) := ((t ^ (q - 1) : ℝ) : ℂ) * laplaceIntegrand p z (W g) t
  let bound (t : ℝ) := t ^ (q - 1) * Real.exp (-(z.im * t))
  have hB : Integrable bound ν := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := q - 1)
      (by linarith) zero_lt_one hz
    simpa only [bound, ν, IntegrableOn, Real.rpow_one, neg_mul] using h
  have hMeas : Measurable (uncurry F) := by
    change Measurable (fun v : (ι → ℝ) × ℝ => ((v.2 ^ (q - 1) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (v.2 : ℂ) * z) *
        Complex.exp (-(Real.Gamma (1 - p) * v.2 ^ p : ℝ) * W v.1)))
    fun_prop
  have hF : Integrable (uncurry F) (G.prod ν) := by
    refine (hB.comp_snd G).mono' hMeas.aestronglyMeasurable ?_
    have hAE : ∀ᵐ v : (ι → ℝ) × ℝ ∂G.prod ν, 0 < v.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_snd)).mpr
        (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hAE] with v hv
    change ‖F v.1 v.2‖ ≤ bound v.2
    unfold F bound
    rw [norm_momentIntegrand hv.le]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ ?_)) (Real.rpow_nonneg hv.le _)
    exact mul_nonneg (re_nonneg_stableRowLaplaceInput hα hα₂ hσ N hA v.1)
      (mul_nonneg hΓ.le (Real.rpow_nonneg hv.le _))
  congr 1
  calc
    _ = ∫ t, ∫ g, F g t ∂G ∂ν := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change ((t ^ (q - 1) : ℝ) : ℂ) * (∫ x, Complex.exp (-(D x * (t : ℂ))) ∂P) =
        ∫ g, ((t ^ (q - 1) : ℝ) : ℂ) * laplaceIntegrand p z (W g) t ∂G
      rw [hInner t ht, integral_const_mul]
    _ = ∫ g, ∫ t, F g t ∂ν ∂G := (integral_integral_swap hF).symm
    _ = _ := rfl

end LevyProbe
