module

public import Gaussian.SchurWickRealCubic
public import Gaussian.SchurWickTraceCubic

/-! The signed cubic Wick contraction for complex symmetric Gaussian row forms. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LevyProbe

/-- The third nonconjugated centered row moment is exactly eight times the
cubic trace. The complex resolvent coefficient is handled by polarization
of real symmetric coefficients. -/
theorem integral_cube_centeredGaussianRow_eq_trace
    {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) (hA : ∀ j k, A j k = A k j) :
    let μ := Measure.pi (fun _ : J => gaussianReal 0 1)
    let F (x : J → ℝ) := (realRowQuadraticForm A x-A.trace)^3
    Integrable F μ ∧ (∫ x, F x ∂μ) = 8*(A^3).trace := by
  intro μ F
  let B := A.map Complex.re
  let C := A.map Complex.im
  let K : Matrix J J ℝ →+* Matrix J J ℂ := Complex.ofRealHom.mapMatrix
  have hEq : A = K B+Complex.I • K C := by
    ext j k
    change A j k = ((A j k).re : ℂ)+Complex.I*((A j k).im : ℂ)
    simpa only [mul_comm Complex.I _] using (Complex.re_add_im (A j k)).symm
  have hB : B.IsHermitian := by
    ext j k
    simpa [B] using congrArg Complex.re (hA k j)
  have hC : C.IsHermitian := by
    ext j k
    simpa [C] using congrArg Complex.im (hA k j)
  have hPlus : (B+C).IsHermitian := hB.add hC
  have hMinus : (B-C).IsHermitian := hB.sub hC
  let Q (M : Matrix J J ℝ) (x : J → ℝ) := Complex.ofReal (x ⬝ᵥ (M *ᵥ x)-M.trace)
  let W (M : Matrix J J ℝ) (x : J → ℝ) := (Q M x)^3
  have hQ (x : J → ℝ) : realRowQuadraticForm A x-A.trace = Q B x+Complex.I*Q C x := by
    apply Complex.ext <;>
      simp only [Q,B,C,realRowQuadraticForm,Matrix.mulVec,dotProduct,Matrix.trace,Matrix.diag,
        Matrix.map_apply,Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,
        Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero,one_mul]
  have hQ₁ (x : J → ℝ) : Q (B+C) x = Q B x+Q C x := by
    simp only [Q,Matrix.add_mulVec,dotProduct_add,Matrix.trace_add,Complex.ofReal_sub,Complex.ofReal_add]
    ring
  have hQ₂ (x : J → ℝ) : Q (B-C) x = Q B x-Q C x := by
    simp only [Q,Matrix.sub_mulVec,dotProduct_sub,Matrix.trace_sub,Complex.ofReal_sub]
    ring
  let L (x : J → ℝ) := 2*W B x-(W (B+C) x+W (B-C) x)/2
  let R (x : J → ℝ) := (W (B+C) x-W (B-C) x)/2-2*W C x
  have hF (x : J → ℝ) : F x = L x+Complex.I*R x := by
    simp only [F,W,L,R,hQ,hQ₁,hQ₂]
    have hI : Complex.I^2 = -1 := by rw [pow_two,Complex.I_mul_I]
    linear_combination (3*Q B x*(Q C x)^2+Complex.I*(Q C x)^3)*hI
  have hTrace (M : Matrix J J ℝ) : (K M^3).trace = Complex.ofReal ((M^3).trace) := by
    rw [← map_pow]
    simp only [K,RingHom.mapMatrix_apply,Matrix.trace,Matrix.diag,Matrix.map_apply,
      Complex.ofRealHom_eq_coe,Complex.ofReal_sum]
  have hMom (M : Matrix J J ℝ) (hM : M.IsHermitian) :
      Integrable (W M) μ ∧ (∫ x, W M x ∂μ) = 8*(K M^3).trace := by
    rw [hTrace]
    exact integral_cube_centeredRealQuadratic_gaussianPi M hM
  obtain ⟨hBi,hBm⟩ := hMom B hB
  obtain ⟨hCi,hCm⟩ := hMom C hC
  obtain ⟨hPi,hPm⟩ := hMom (B+C) hPlus
  obtain ⟨hMi,hMm⟩ := hMom (B-C) hMinus
  have hLP : Integrable L μ := (hBi.const_mul 2).sub ((hPi.add hMi).div_const 2)
  have hRP : Integrable R μ := ((hPi.sub hMi).div_const 2).sub (hCi.const_mul 2)
  have hL : (∫ x, L x ∂μ) =
      2*(∫ x, W B x ∂μ)-((∫ x, W (B+C) x ∂μ)+(∫ x, W (B-C) x ∂μ))/2 := by
    unfold L
    rw [integral_sub (f := fun x => 2*W B x) (g := fun x => (W (B+C) x+W (B-C) x)/2)
      (hBi.const_mul 2) ((hPi.add hMi).div_const 2),integral_const_mul,
      integral_div,integral_add hPi hMi]
  have hR : (∫ x, R x ∂μ) =
      ((∫ x, W (B+C) x ∂μ)-(∫ x, W (B-C) x ∂μ))/2-2*(∫ x, W C x ∂μ) := by
    unfold R
    rw [integral_sub (f := fun x => (W (B+C) x-W (B-C) x)/2) (g := fun x => 2*W C x)
      ((hPi.sub hMi).div_const 2) (hCi.const_mul 2),integral_const_mul,
      integral_div,integral_sub hPi hMi]
  refine ⟨(hLP.add (hRP.const_mul _)).congr (ae_of_all _ fun x => (hF x).symm),?_⟩
  simp_rw [hF]
  rw [integral_add hLP (hRP.const_mul _),integral_const_mul,hL,hR,hBm,hCm,hPm,hMm,
    map_add,map_sub,hEq,trace_cube_matrix_complex_polarization]
  ring

end LevyProbe
