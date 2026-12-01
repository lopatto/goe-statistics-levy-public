module

public import Gaussian.QuadraticTraceConcentration
import Gaussian.GOEQuadraticNoise
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The exact Gaussian `L²` norm of a centered symmetric quadratic form. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory WithLp Unitary
open scoped BigOperators RealInnerProductSpace

namespace LevyProbe

private theorem sum_sq_eigenvalues_eq_frobenius {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) (hA : A.IsHermitian) :
    (∑ j, (hA.eigenvalues j)^2) = ∑ j, ∑ k, (A j k)^2 := by
  let D := diagonal hA.eigenvalues
  let U := hA.eigenvectorUnitary
  let c := conjStarAlgAut ℝ (Matrix J J ℝ) U
  have hAd : A = c D := by
    simpa only [c,D,U,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hA.spectral_theorem
  have hSym (j k : J) : A k j = A j k := by
    simpa using congrArg (fun M : Matrix J J ℝ => M j k) hA
  calc
    _ = (D*D).trace := by
      simp [D,diagonal_mul_diagonal,pow_two]
    _ = (c (D*D)).trace := by
      simp only [c,conjStarAlgAut_apply]
      rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    _ = (A*A).trace := by rw [map_mul, ← hAd]
    _ = _ := by simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,hSym,← pow_two]

private theorem integral_sq_centeredRealQuadratic_gaussianPi {J : Type*}
    [Fintype J] [DecidableEq J] (A : Matrix J J ℝ) (hA : A.IsHermitian) :
    let μ := Measure.pi fun _ : J => gaussianReal 0 1
    let Q (x : J → ℝ) := (x ⬝ᵥ (A *ᵥ x) - A.trace)^2
    Integrable Q μ ∧ (∫ x, Q x ∂μ) = 2*(∑ j, ∑ k, (A j k)^2) := by
  intro μ Q
  let V := EuclideanSpace ℝ J
  let ν := stdGaussian V
  let b := hA.eigenvectorBasis
  let c := EuclideanSpace.basisFun J ℝ
  let L := Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ) A
  let F (x : V) := (⟪x, L x⟫ - A.trace)^2
  have hF : Measurable F := by unfold F; fun_prop
  let g (d : OrthonormalBasis J ℝ V) (x : J → ℝ) : V := ∑ j, x j • d j
  have hg (d : OrthonormalBasis J ℝ V) : MeasurePreserving (g d) μ ν :=
    ⟨by unfold g; fun_prop,(stdGaussian_eq_map_pi_orthonormalBasis d).symm⟩
  have hC (x : J → ℝ) : F (g c x) = Q x := by
    have hc : g c x = WithLp.toLp 2 x := by
      simpa only [g,c,EuclideanSpace.basisFun_repr,WithLp.ofLp_toLp] using
        (EuclideanSpace.basisFun J ℝ).sum_repr (WithLp.toLp 2 x)
    rw [hc]
    change (inner ℝ (WithLp.toLp 2 x) (L (WithLp.toLp 2 x)) - A.trace)^2 = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [L,Q,Matrix.ofLp_toEuclideanCLM,star_trivial]
    rw [dotProduct_comm]
  have hEigen (j : J) : L (b j) = hA.eigenvalues j • b j := by
    apply WithLp.ofLp_injective 2
    simpa only [L,b,Matrix.ofLp_toEuclideanCLM,WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis j
  have hB (x : J → ℝ) : F (g b x) =
      (∑ j, hA.eigenvalues j*(x j^2-1))^2 := by
    unfold F g
    rw [map_sum]
    simp only [map_smul,hEigen,smul_smul]
    rw [b.orthonormal.inner_sum, hA.trace_eq_sum_eigenvalues, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [starRingEnd_apply,star_trivial,RCLike.ofReal_real_eq_id,id_eq]
    ring
  let P (x : J → ℝ) := ∑ j, hA.eigenvalues j*(x j^2-1)
  have hMoment := weightedCenteredSquare_gaussianPi_moments (fun _ : J => 1) hA.eigenvalues
  have hIntP : Integrable (fun x => (P x)^2) μ := by
    simpa only [P,NNReal.coe_one] using hMoment.1.integrable_sq
  have hIntF : Integrable F ν := (hg b).integrable_comp hF.aestronglyMeasurable |>.mp (by
    rw [show F ∘ g b = (fun x => (P x)^2) from funext hB]
    exact hIntP)
  have hIntQ : Integrable Q μ := by
    have h := (hg c).integrable_comp_of_integrable hIntF
    rwa [show F ∘ g c = Q from funext hC] at h
  refine ⟨hIntQ,?_⟩
  calc
    (∫ x, Q x ∂μ) = ∫ x, F (g c x) ∂μ := by simp only [hC]
    _ = ∫ v, F v ∂ν := by rw [← (hg c).map_eq, integral_map (hg c).measurable.aemeasurable
      hF.aestronglyMeasurable]
    _ = ∫ x, F (g b x) ∂μ := by rw [← (hg b).map_eq, integral_map (hg b).measurable.aemeasurable
      hF.aestronglyMeasurable]
    _ = ∑ j, 2*(hA.eigenvalues j)^2 := by
      simpa only [hB,NNReal.coe_one,one_pow,mul_one] using hMoment.2.2
    _ = _ := by rw [← Finset.mul_sum,sum_sq_eigenvalues_eq_frobenius A hA]

/-- For a complex symmetric coefficient and independent real standard Gaussian
entries, the centered row form has exact squared norm equal to twice its squared
Frobenius norm. -/
theorem integral_norm_sq_centeredGaussianRow_eq_frobenius {J : Type*}
    [Fintype J] [DecidableEq J] (A : Matrix J J ℂ) (hA : ∀ j k, A j k = A k j) :
    let μ := Measure.pi fun _ : J => gaussianReal 0 1
    let Q (x : J → ℝ) := ‖realRowQuadraticForm A x - A.trace‖^2
    Integrable Q μ ∧ (∫ x, Q x ∂μ) = 2*(∑ j, ∑ k, ‖A j k‖^2) := by
  intro μ Q
  let A₁ := A.map Complex.re
  let A₂ := A.map Complex.im
  have hA₁ : A₁.IsHermitian := by
    ext j k
    simpa [A₁] using congrArg Complex.re (hA k j)
  have hA₂ : A₂.IsHermitian := by
    ext j k
    simpa [A₂] using congrArg Complex.im (hA k j)
  let f₁ (x : J → ℝ) := (x ⬝ᵥ (A₁ *ᵥ x) - A₁.trace)^2
  let f₂ (x : J → ℝ) := (x ⬝ᵥ (A₂ *ᵥ x) - A₂.trace)^2
  have hQ (x : J → ℝ) : Q x = f₁ x+f₂ x := by
    dsimp only [Q]
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,
      realRowQuadraticForm,Matrix.mulVec,dotProduct,Matrix.trace,Matrix.diag,Complex.re_sum,
      Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,zero_add,add_zero,f₁,f₂,A₁,A₂,Matrix.map_apply,pow_two]
  have h₁ := integral_sq_centeredRealQuadratic_gaussianPi A₁ hA₁
  have h₂ := integral_sq_centeredRealQuadratic_gaussianPi A₂ hA₂
  change Integrable f₁ μ ∧ (∫ x, f₁ x ∂μ) = 2*(∑ j, ∑ k, (A₁ j k)^2) at h₁
  change Integrable f₂ μ ∧ (∫ x, f₂ x ∂μ) = 2*(∑ j, ∑ k, (A₂ j k)^2) at h₂
  rw [show Q = f₁+f₂ from funext hQ]
  refine ⟨h₁.1.add h₂.1,?_⟩
  rw [integral_add' h₁.1 h₂.1,h₁.2,h₂.2,← mul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (A j k).re^2 + (A j k).im^2 = ‖A j k‖^2
  rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]

end LevyProbe
