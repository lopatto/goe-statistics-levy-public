module

public import Gaussian.SchurWickRow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The nonconjugated Wick contraction at two spectral parameters. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LevyProbe

private def centeredRealRowForm {J : Type*} [Fintype J]
    (A : Matrix J J ℝ) (x : J → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x) - A.trace

private theorem centeredRealRowForm_add {J : Type*} [Fintype J]
    (A B : Matrix J J ℝ) (x : J → ℝ) :
    centeredRealRowForm (A+B) x = centeredRealRowForm A x+centeredRealRowForm B x := by
  simp only [centeredRealRowForm, Matrix.add_mulVec, dotProduct_add, Matrix.trace_add]
  ring

private theorem integral_sq_centeredRealRowForm {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) (hA : ∀ j k, A j k = A k j) :
    let μ := Measure.pi fun _ : J => gaussianReal 0 1
    let F (x : J → ℝ) := (centeredRealRowForm A x)^2
    Integrable F μ ∧ (∫ x, F x ∂μ) = 2*∑ j, ∑ k, (A j k)^2 := by
  intro μ F
  let C := A.map Complex.ofReal
  have hC (j k : J) : C j k = C k j := congrArg Complex.ofReal (hA j k)
  have hEq (x : J → ℝ) : realRowQuadraticForm C x - C.trace = (centeredRealRowForm A x : ℂ) := by
    simp only [centeredRealRowForm, realRowQuadraticForm, Matrix.mulVec, dotProduct, Matrix.trace,
      Matrix.diag, C, Matrix.map_apply, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum]
  have hNorm (x : J → ℝ) : ‖realRowQuadraticForm C x - C.trace‖^2 = F x := by
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hEntry (j k : J) : ‖C j k‖^2 = (A j k)^2 := by
    change ‖(A j k : ℂ)‖^2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [hNorm,hEntry] using integral_norm_sq_centeredGaussianRow_eq_frobenius C hC

private theorem integral_mul_centeredRealRowForm {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℝ) (hA : ∀ j k, A j k = A k j) (hB : ∀ j k, B j k = B k j) :
    let μ := Measure.pi fun _ : J => gaussianReal 0 1
    let F (x : J → ℝ) := centeredRealRowForm A x * centeredRealRowForm B x
    Integrable F μ ∧ (∫ x, F x ∂μ) = 2*∑ j, ∑ k, A j k*B j k := by
  intro μ F
  let Q (M : Matrix J J ℝ) (x : J → ℝ) := (centeredRealRowForm M x)^2
  have hA' : Integrable (Q A) μ ∧ (∫ x, Q A x ∂μ) = 2*∑ j, ∑ k, (A j k)^2 :=
    integral_sq_centeredRealRowForm A hA
  have hB' : Integrable (Q B) μ ∧ (∫ x, Q B x ∂μ) = 2*∑ j, ∑ k, (B j k)^2 :=
    integral_sq_centeredRealRowForm B hB
  have hC (j k : J) : (A+B) j k = (A+B) k j := by simp only [Matrix.add_apply,hA j k,hB j k]
  have hC' : Integrable (Q (A+B)) μ ∧ (∫ x, Q (A+B) x ∂μ) = 2*∑ j, ∑ k, ((A+B) j k)^2 :=
    integral_sq_centeredRealRowForm (A+B) hC
  have hF (x : J → ℝ) : F x = (Q (A+B) x-Q A x-Q B x)/2 := by
    simp only [F,Q,centeredRealRowForm_add]
    ring
  have hInt := (((hC'.1.sub hA'.1).sub hB'.1).div_const (2:ℝ))
  refine ⟨hInt.congr (ae_of_all _ fun x => (hF x).symm),?_⟩
  simp_rw [hF]
  have hMinus : Integrable (fun x => Q (A+B) x-Q A x) μ := hC'.1.sub hA'.1
  rw [integral_div, integral_sub hMinus hB'.1, integral_sub hC'.1 hA'.1, hC'.2,hA'.2,hB'.2]
  have hS : (∑ j, ∑ k, ((A+B) j k)^2)-(∑ j, ∑ k, (A j k)^2)-(∑ j, ∑ k, (B j k)^2) =
      2*∑ j, ∑ k, A j k*B j k := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, Matrix.add_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  linarith only [hS]

private theorem centeredComplexRowForm_re_im {J : Type*} [Fintype J]
    (A : Matrix J J ℂ) (x : J → ℝ) :
    (realRowQuadraticForm A x - A.trace).re = centeredRealRowForm (A.map Complex.re) x ∧
    (realRowQuadraticForm A x - A.trace).im = centeredRealRowForm (A.map Complex.im) x := by
  simp only [centeredRealRowForm, realRowQuadraticForm, Matrix.mulVec, dotProduct, Matrix.trace,
    Matrix.diag, Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Matrix.map_apply, zero_mul, mul_zero,
    sub_zero, zero_add, add_zero, and_self]

/-- The exact Gaussian product expectation for complex symmetric coefficient
matrices at two spectral parameters, using the ordinary bilinear product. -/
theorem integral_mul_centeredGaussianRow_eq_trace {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℂ) (hA : ∀ j k, A j k = A k j) (hB : ∀ j k, B j k = B k j) :
    let μ := Measure.pi fun _ : J => gaussianReal 0 1
    let F (x : J → ℝ) := (realRowQuadraticForm A x - A.trace) * (realRowQuadraticForm B x - B.trace)
    Integrable F μ ∧ (∫ x, F x ∂μ) = 2*(A*B).trace := by
  intro μ F
  let Ar := A.map Complex.re
  let Ai := A.map Complex.im
  let Br := B.map Complex.re
  let Bi := B.map Complex.im
  have hAr (j k : J) : Ar j k = Ar k j := congrArg Complex.re (hA j k)
  have hAi (j k : J) : Ai j k = Ai k j := congrArg Complex.im (hA j k)
  have hBr (j k : J) : Br j k = Br k j := congrArg Complex.re (hB j k)
  have hBi (j k : J) : Bi j k = Bi k j := congrArg Complex.im (hB j k)
  let R (C D : Matrix J J ℝ) (x : J → ℝ) := centeredRealRowForm C x*centeredRealRowForm D x
  have hR (C D : Matrix J J ℝ) (hC : ∀ j k, C j k = C k j) (hD : ∀ j k, D j k = D k j) :
      Integrable (R C D) μ ∧ (∫ x, R C D x ∂μ) = 2*∑ j, ∑ k, C j k*D j k :=
    integral_mul_centeredRealRowForm C D hC hD
  have hrr := hR Ar Br hAr hBr
  have hii := hR Ai Bi hAi hBi
  have hri := hR Ar Bi hAr hBi
  have hir := hR Ai Br hAi hBr
  let R₀ (x : J → ℝ) := R Ar Br x-R Ai Bi x
  let R₁ (x : J → ℝ) := R Ar Bi x+R Ai Br x
  have hE (x : J → ℝ) : F x = (R₀ x : ℂ)+Complex.I*(R₁ x : ℂ) := by
    obtain ⟨hA₁,hA₂⟩ := centeredComplexRowForm_re_im A x
    obtain ⟨hB₁,hB₂⟩ := centeredComplexRowForm_re_im B x
    apply Complex.ext
    · simp only [F,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero,hA₁,hA₂,hB₁,hB₂,R₀,R,Ar,Ai,Br,Bi]
    · simp only [F,Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,zero_mul,one_mul,zero_add,hA₁,hA₂,hB₁,hB₂,R₁,R,Ar,Ai,Br,Bi]
  have h₀ : Integrable R₀ μ := hrr.1.sub hii.1
  have h₁ : Integrable R₁ μ := hri.1.add hir.1
  refine ⟨(h₀.ofReal.add (h₁.ofReal.const_mul Complex.I)).congr (ae_of_all _ fun x => (hE x).symm),?_⟩
  simp_rw [hE]
  rw [integral_add (f := fun x => (R₀ x : ℂ)) (g := fun x => Complex.I*(R₁ x : ℂ))
    h₀.ofReal (h₁.ofReal.const_mul Complex.I), integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal]
  dsimp only [R₀,R₁]
  rw [integral_sub hrr.1 hii.1, integral_add hri.1 hir.1, hrr.2,hii.2,hri.2,hir.2]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, hB]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  apply Complex.ext <;> simp [Ar,Ai,Br,Bi,Complex.mul_re,Complex.mul_im] <;> ring

end LevyProbe
