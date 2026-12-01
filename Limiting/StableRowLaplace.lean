module

public import Limiting.StableRowMixture
public import Limiting.GaussianStableNormalization
import Mathlib.MeasureTheory.Integral.Pi

/-! Scaled stable-row Laplace identities for frozen scalar and angular coefficients. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate Real

namespace LevyProbe

/-- A stable marginal scaled by the size parameter of the whole matrix. -/
def scaledStableMarginal (α : ℝ) (N : ℕ) (μ : Measure ℝ) : Measure ℝ :=
  Measure.map (fun x : ℝ => (N : ℝ) ^ (-1 / α) * x) μ

theorem isProbabilityMeasure_scaledStableMarginal (α : ℝ) (N : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (scaledStableMarginal α N μ) := by
  have hMeas : Measurable (fun x : ℝ => (N : ℝ) ^ (-1 / α) * x) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).mpr inferInstance

private theorem isStableLaw_map_pos_mul {α σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) {μ : Measure ℝ}
    (hμ : IsStableLaw α σ μ) : IsStableLaw α (c * σ) (Measure.map (fun x : ℝ => c * x) μ) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hMeas : Measurable (fun x : ℝ => c * x) := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).2 inferInstance, ?_⟩
  intro t
  have hf : Measurable (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) := by fun_prop
  rw [integral_map hMeas.aemeasurable hf.aestronglyMeasurable]
  have hF (x : ℝ) : Complex.exp (Complex.I * (t : ℂ) * ((c * x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((c * t : ℝ) : ℂ) * (x : ℂ)) := by
    push_cast
    congr 1
    ring
  simp_rw [hF]
  rw [hμ.2, abs_mul, abs_of_pos hc]
  change ((Real.exp (-(σ ^ α) * ((c * |t|) ^ α))) : ℂ) =
    ((Real.exp (-((c * σ) ^ α) * (|t| ^ α))) : ℂ)
  rw [Real.mul_rpow hc.le (abs_nonneg _), Real.mul_rpow hc.le hσ.le]
  apply congrArg (fun x : ℝ => (Real.exp x : ℂ))
  ring

/-- `stablerowmixture`: the Gaussian exponent after the entry-size scaling. -/
def stableRowGaussianArgument {ι : Type*} [Fintype ι] (α σ : ℝ) (N : ℕ)
    (A : ι → ℂ) (g : ι → ℝ) : ℂ :=
  ((((2 : ℝ) ^ (α / 2) * σ ^ α / (N : ℝ) : ℝ)) : ℂ) *
    ∑ j, A j ^ ((α / 2 : ℝ) : ℂ) * ((|g j| ^ α : ℝ) : ℂ)

/-- `stablerowmixture`: scalar conditional Laplace identity, written as an identity for each
frozen set of coefficients. The size `N` remains the matrix size when `ι` indexes a minor row. -/
theorem integral_cexp_neg_scaledStableRow {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) {μ : Measure ℝ}
    (hμ : IsStableLaw α σ μ) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    (A : ι → ℂ) (hA : ∀ j, 0 ≤ (A j).re) :
    (∫ x : ι → ℝ, Complex.exp (-(t : ℂ) * ∑ j, A j * ((x j ^ 2 : ℝ) : ℂ))
      ∂Measure.pi (fun _ => scaledStableMarginal α N μ)) =
      ∫ g : ι → ℝ, Complex.exp (-((t ^ (α / 2) : ℝ) : ℂ) * stableRowGaussianArgument α σ N A g)
        ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  let c := (N : ℝ) ^ (-1 / α)
  have hNRe : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc : 0 < c := Real.rpow_pos_of_pos hNRe _
  have hLaw : IsStableLaw α (c * σ) (scaledStableMarginal α N μ) := isStableLaw_map_pos_mul hσ hc hμ
  have hcPow : c ^ α = (N : ℝ)⁻¹ := by
    unfold c
    rw [← Real.rpow_mul hNRe.le, neg_div, neg_mul, one_div_mul_cancel hα.ne', Real.rpow_neg_one]
  let Q (j : ι) := (t : ℂ) * A j
  have hQ (j : ι) : 0 ≤ (Q j).re := by
    unfold Q
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg ht (hA j)
  have hL (x : ι → ℝ) : -(t : ℂ) * (∑ j, A j * ((x j ^ 2 : ℝ) : ℂ)) =
      -(∑ j, Q j * ((x j ^ 2 : ℝ) : ℂ)) := by
    rw [neg_mul, Finset.mul_sum]
    simp only [Q, mul_assoc]
  simp_rw [hL]
  rw [integral_cexp_neg_sum_square_stableRow hα hα₂ (mul_pos hc hσ) hLaw Q hQ]
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  congr 1
  unfold Q stableRowGaussianArgument
  simp_rw [cpow_nonneg_real_mul ht, mul_assoc]
  rw [← Finset.mul_sum, Real.mul_rpow hc.le hσ.le, hcPow]
  push_cast
  ring

/-- `ipjp`: the real-linear angular pairing used for the scalar resolvent moments. -/
def angularPairing (x u : ℂ) : ℂ := x * (u.re : ℂ) + conj x * (u.im : ℂ)

theorem angularPairing_re (x u : ℂ) : (angularPairing x u).re = x.re * (u.re + u.im) := by
  simp [angularPairing, Complex.mul_re]
  ring

theorem angularPairing_im (x u : ℂ) : (angularPairing x u).im = x.im * (u.re - u.im) := by
  simp [angularPairing, Complex.mul_im]
  ring

theorem angularPairing_nonneg_re {x u : ℂ} (hx : 0 ≤ x.re) (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) :
    0 ≤ (angularPairing x u).re := by
  rw [angularPairing_re]
  exact mul_nonneg hx (add_nonneg hu hu')

/-- The angular Laplace identity follows from the scalar row formula with paired coefficients. -/
theorem integral_cexp_neg_scaledStableRow_paired {ι : Type*} [Fintype ι]
    {α σ : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hσ : 0 < σ) {μ : Measure ℝ}
    (hμ : IsStableLaw α σ μ) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    (A : ι → ℂ) (hA : ∀ j, 0 ≤ (A j).re) {u : ℂ} (hu : 0 ≤ u.re) (hu' : 0 ≤ u.im) :
    (∫ x : ι → ℝ,
      Complex.exp (-(t : ℂ) * ∑ j, angularPairing (A j) u * ((x j ^ 2 : ℝ) : ℂ))
        ∂Measure.pi (fun _ => scaledStableMarginal α N μ)) =
      ∫ g : ι → ℝ,
        Complex.exp (-((t ^ (α / 2) : ℝ) : ℂ) *
          stableRowGaussianArgument α σ N (fun j => angularPairing (A j) u) g)
          ∂Measure.pi (fun _ => gaussianReal 0 1) :=
  integral_cexp_neg_scaledStableRow hα hα₂ hσ hμ hN ht _
    (fun j => angularPairing_nonneg_re (hA j) hu hu')

/-- `z`: the Gaussian argument is normalized by its exact absolute Gaussian mean. -/
theorem stableRowGaussianArgument_normalized {ι : Type*} [Fintype ι]
    {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) (N : ℕ) (A : ι → ℂ) (g : ι → ℝ) :
    let m := ∫ x : ℝ, |x| ^ α ∂gaussianReal 0 1
    stableRowGaussianArgument α (stableScale α) N A g =
      ((Real.Gamma (1 - α / 2) / (N : ℝ) : ℝ) : ℂ) *
        ∑ j, A j ^ ((α / 2 : ℝ) : ℂ) * ((|g j| ^ α / m : ℝ) : ℂ) := by
  dsimp only
  let m := ∫ x : ℝ, |x| ^ α ∂gaussianReal 0 1
  have hm : 0 < m := by
    unfold m
    rw [integral_abs_rpow_standardGaussian_eq hα]
    exact div_pos (Real.Gamma_pos_of_pos hα) (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.Gamma_pos_of_pos (half_pos hα)))
  have hNorm : (2 : ℝ) ^ (α / 2) * (stableScale α) ^ α * m = Real.Gamma (1 - α / 2) :=
    stableScale_gaussian_abs_rpow_normalization hα hα₂
  let c := (2 : ℝ) ^ (α / 2) * (stableScale α) ^ α
  have hCoeff : (Real.Gamma (1 - α / 2) / (N : ℝ) : ℝ) = (c / (N : ℝ)) * m := by
    rw [← hNorm]
    unfold c
    ring
  have hSum : (m : ℂ) * ∑ j, A j ^ ((α / 2 : ℝ) : ℂ) * ((|g j| ^ α / m : ℝ) : ℂ) =
      ∑ j, A j ^ ((α / 2 : ℝ) : ℂ) * ((|g j| ^ α : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_div (|g j| ^ α) m]
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    rw [mul_left_comm (m : ℂ), mul_div_cancel₀ _ hmC]
  change ((c / (N : ℝ) : ℝ) : ℂ) * ∑ j, A j ^ ((α / 2 : ℝ) : ℂ) * ((|g j| ^ α : ℝ) : ℂ) =
    ((Real.Gamma (1 - α / 2) / (N : ℝ) : ℝ) : ℂ) *
      ∑ j, A j ^ ((α / 2 : ℝ) : ℂ) * ((|g j| ^ α / m : ℝ) : ℂ)
  rw [hCoeff, Complex.ofReal_mul, mul_assoc, hSum]

/-- The angular pairing is additive in the resolvent coefficient. -/
theorem angularPairing_add_left (x y u : ℂ) :
    angularPairing (x + y) u = angularPairing x u + angularPairing y u := by
  simp only [angularPairing, map_add]
  ring

/-- Real coefficients in the row quadratic form pull through the pairing. -/
theorem angularPairing_real_mul_left (a : ℝ) (x u : ℂ) :
    angularPairing ((a : ℂ) * x) u = (a : ℂ) * angularPairing x u := by
  simp only [angularPairing, map_mul, Complex.conj_ofReal]
  ring

theorem angularPairing_sum_left {ι : Type*} (s : Finset ι) (A : ι → ℂ) (u : ℂ) :
    angularPairing (∑ j ∈ s, A j) u = ∑ j ∈ s, angularPairing (A j) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [angularPairing]
  | insert j s hj ih => simp [hj, angularPairing_add_left, ih]

theorem angularPairing_real_mul_right (r : ℝ) (x u : ℂ) :
    angularPairing x ((r : ℂ) * u) = (r : ℂ) * angularPairing x u := by
  simp only [angularPairing, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_mul]
  ring

/-- The reflected argument gives the exact inverse pairing identity. -/
theorem angularPairing_inv (x u : ℂ) : angularPairing x⁻¹ u =
    angularPairing x (Complex.I * conj u) / (Complex.normSq x : ℂ) := by
  apply Complex.ext
  · rw [angularPairing_re, Complex.div_ofReal_re, angularPairing_re, Complex.inv_re]
    simp only [Complex.I_mul_re, Complex.I_mul_im, Complex.conj_im, Complex.conj_re, neg_neg]
    ring
  · rw [angularPairing_im, Complex.div_ofReal_im, angularPairing_im, Complex.inv_im]
    simp only [Complex.I_mul_re, Complex.I_mul_im, Complex.conj_im, Complex.conj_re, neg_neg]
    ring

end LevyProbe
