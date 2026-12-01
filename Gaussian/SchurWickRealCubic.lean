module

public import Gaussian.SchurWickCubicCoordinates
public import Gaussian.SchurWickRow
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Orthogonal invariance transports the independent cubic moments to real symmetric row forms. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory WithLp Unitary
open scoped BigOperators RealInnerProductSpace

namespace LevyProbe

private theorem sum_cube_eigenvalues_eq_trace {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) (hA : A.IsHermitian) :
    (∑ j, (hA.eigenvalues j)^3) = (A^3).trace := by
  let D := diagonal hA.eigenvalues
  let U := hA.eigenvectorUnitary
  let c := conjStarAlgAut ℝ (Matrix J J ℝ) U
  have hD : A = c D := by
    simpa only [c,D,U,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hA.spectral_theorem
  calc
    _ = (D^3).trace := by
      simp [D,pow_succ,Matrix.diagonal_mul_diagonal]
    _ = (c (D^3)).trace := by
      simp only [c,conjStarAlgAut_apply]
      rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
    _ = _ := by rw [map_pow,← hD]

/-- The real symmetric Wick cube is eight times the trace of the cubed
coefficient, viewed in the complex field used for resolvent moments. -/
theorem integral_cube_centeredRealQuadratic_gaussianPi
    {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ) (hA : A.IsHermitian) :
    let μ := Measure.pi (fun _ : J => gaussianReal 0 1)
    let Q (x : J → ℝ) := (Complex.ofReal (x ⬝ᵥ (A *ᵥ x)-A.trace))^3
    Integrable Q μ ∧ (∫ x, Q x ∂μ) = 8*Complex.ofReal ((A^3).trace) := by
  intro μ Q
  let V := EuclideanSpace ℝ J
  let ν := stdGaussian V
  let b := hA.eigenvectorBasis
  let c := EuclideanSpace.basisFun J ℝ
  let L := Matrix.toEuclideanCLM (n := J) (𝕜 := ℝ) A
  let F (x : V) := (Complex.ofReal (⟪x,L x⟫-A.trace))^3
  have hF : Measurable F := by unfold F; fun_prop
  let g (d : OrthonormalBasis J ℝ V) (x : J → ℝ) : V := ∑ j, x j • d j
  have hg (d : OrthonormalBasis J ℝ V) : MeasurePreserving (g d) μ ν :=
    ⟨by unfold g; fun_prop,(stdGaussian_eq_map_pi_orthonormalBasis d).symm⟩
  have hC (x : J → ℝ) : F (g c x) = Q x := by
    have hc : g c x = WithLp.toLp 2 x := by
      simpa only [g,c,EuclideanSpace.basisFun_repr,WithLp.ofLp_toLp] using
        (EuclideanSpace.basisFun J ℝ).sum_repr (WithLp.toLp 2 x)
    rw [hc]
    change (Complex.ofReal (inner ℝ (WithLp.toLp 2 x) (L (WithLp.toLp 2 x))-A.trace))^3 = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [L,Q,Matrix.ofLp_toEuclideanCLM,star_trivial]
    rw [dotProduct_comm]
  have hEigen (j : J) : L (b j) = hA.eigenvalues j • b j := by
    apply WithLp.ofLp_injective 2
    simpa only [L,b,Matrix.ofLp_toEuclideanCLM,WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis j
  let P (x : J → ℝ) := (∑ j, (hA.eigenvalues j : ℂ)*Complex.ofReal (x j^2-1))^3
  have hB (x : J → ℝ) : F (g b x) = P x := by
    unfold F g P
    rw [map_sum]
    simp only [map_smul,hEigen,smul_smul]
    rw [b.orthonormal.inner_sum,hA.trace_eq_sum_eigenvalues,← Finset.sum_sub_distrib,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [starRingEnd_apply,star_trivial,RCLike.ofReal_real_eq_id,id_eq,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
    ring
  have hMom : Integrable P μ ∧ (∫ x, P x ∂μ) = 8*∑ j, ((hA.eigenvalues j : ℂ)^3) :=
    integral_cube_weightedCenteredSquare_gaussianPi (fun j => hA.eigenvalues j)
  have hFi : Integrable F ν := (hg b).integrable_comp hF.aestronglyMeasurable |>.1
    (by simpa only [Function.comp_def,hB] using hMom.1)
  refine ⟨(hg c).integrable_comp_of_integrable hFi |>.congr (ae_of_all _ hC),?_⟩
  calc
    (∫ x, Q x ∂μ) = ∫ x, F (g c x) ∂μ := by simp only [hC]
    _ = ∫ v, F v ∂ν := by
      rw [← (hg c).map_eq,integral_map (hg c).measurable.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ x, F (g b x) ∂μ := by
      rw [← (hg b).map_eq,integral_map (hg b).measurable.aemeasurable hF.aestronglyMeasurable]
    _ = 8*∑ j, ((hA.eigenvalues j : ℂ)^3) := by simpa only [hB] using hMom.2
    _ = _ := by simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, sum_cube_eigenvalues_eq_trace A hA]

end LevyProbe
