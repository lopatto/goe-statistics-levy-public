module

public import Gaussian.FreeCDFSpectralSymmetry
import Rigidity.Spectrum.Eigenvalues

/-! A Euclidean volume cap on which the Rayleigh observation detects a large operator norm. -/

@[expose] public section

noncomputable section

open Matrix Metric Rigidity
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace LevyProbe

/-- The real Rayleigh observation of the filled upper triangle. -/
def goeQuadratic {n : ℕ} (x : UpperEntries n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill x) y⟫

private theorem exists_eigenvector_abs_eq_opNorm {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (ev : ℝ), ‖v‖ = 1 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill x) v = ev • v ∧
      |ev| = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill x)‖ := by
  let A := symmetricFill x
  let hA := symmetricFill_isHermitian x
  let v₀ : Fin n := ⟨0,hn⟩
  let v₁ : Fin n := ⟨n-1,by omega⟩
  have hNorm : ‖A‖ = max (eigAsc hA v₁) (-eigAsc hA v₀) := norm_eq_max_eigAsc hA hn
  have hEig : ∃ i : Fin n, |eigAsc hA i| = ‖A‖ := by
    rcases le_total (eigAsc hA v₁) (-eigAsc hA v₀) with h|h
    · have he : ‖A‖ = -eigAsc hA v₀ := hNorm.trans (max_eq_right h)
      have hneg : eigAsc hA v₀ ≤ 0 := by linarith only [he,norm_nonneg A]
      exact ⟨v₀,(abs_of_nonpos hneg).trans he.symm⟩
    · have he : ‖A‖ = eigAsc hA v₁ := hNorm.trans (max_eq_left h)
      have hpos : 0 ≤ eigAsc hA v₁ := he ▸ norm_nonneg A
      exact ⟨v₁,(abs_of_nonneg hpos).trans he.symm⟩
  obtain ⟨i,hi⟩ := hEig
  obtain ⟨e,he⟩ := exists_ascendingGOEEigenvalue_reindex x
  have hi' : hA.eigenvalues (e i) = eigAsc hA i :=
    congrFun he i
  let v := hA.eigenvectorBasis (e i)
  let ev := hA.eigenvalues (e i)
  refine ⟨v,ev,hA.eigenvectorBasis.orthonormal.1 _,?_,?_⟩
  · apply WithLp.ofLp_injective 2
    exact hA.mulVec_eigenvectorBasis (e i)
  · rw [show ev = eigAsc hA i from hi', hi, Matrix.l2_opNorm_def]
    rfl

private theorem norm_sq_sub_smul_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v y : H} (hv : ‖v‖ = 1) (a : ℝ) :
    let p := ⟪v,y⟫
    let u := y-p • v
    ‖y-a • v‖^2 = (p-a)^2+‖u‖^2 := by
  intro p u
  have hPerp : ⟪v,u⟫ = 0 := by
    unfold u
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    change p - p * 1^2 = 0
    ring
  have hShift : y-a • v = (p-a) • v+u := by
    unfold u
    rw [sub_smul]
    abel
  rw [hShift,norm_add_sq_real,real_inner_smul_left,hPerp,norm_smul,hv,Real.norm_eq_abs,
    mul_one,sq_abs]
  ring

private theorem abs_quadratic_observation_ge_of_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) (hT : T.toLinearMap.IsSymmetric)
    {v y : H} (hv : ‖v‖ = 1) {ev : ℝ} (he : T v = ev • v) (hEigenvalue : |ev| = ‖T‖)
    (hy : y ∈ ball ((4/5 : ℝ) • v) (1/5)) :
    (7/8 : ℝ)*‖T‖*‖y‖^2 ≤ |⟪y,T y⟫| := by
  let p := ⟪v,y⟫
  let u := y-p • v
  have hy' : ‖y-(4/5 : ℝ) • v‖ < 1/5 := by simpa only [mem_ball,dist_eq_norm] using hy
  have hNorm : ‖y‖^2 = p^2+‖u‖^2 := by
    simpa only [zero_smul,sub_zero] using norm_sq_sub_smul_eigenvector (y := y) hv 0
  have hBall := norm_sq_sub_smul_eigenvector (y := y) hv (4/5)
  have hSquare := pow_le_pow_left₀ (norm_nonneg _) hy'.le 2
  have hProjection : 15*‖u‖^2 ≤ p^2 := by
    change ‖y-(4/5 : ℝ) • v‖^2 = (p-4/5)^2+‖u‖^2 at hBall
    nlinarith only [hBall,hSquare,sq_nonneg (p-3/4)]
  have hPerp : ⟪v,u⟫ = 0 := by
    unfold u
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    change p-p*1^2=0
    ring
  have hOrtho : ⟪v,T u⟫ = 0 := by
    have h := hT v u
    change ⟪T v,u⟫ = ⟪v,T u⟫ at h
    rw [← h,he,real_inner_smul_left,hPerp,mul_zero]
  have hOrtho' : ⟪u,v⟫ = 0 := (real_inner_comm v u).trans hPerp
  have hydec : y = p • v+u := by unfold u; abel
  have hQuad : ⟪y,T y⟫ = ev*p^2+⟪u,T u⟫ := by
    conv_lhs => rw [hydec]
    simp only [map_add,map_smul,he,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,hOrtho,hOrtho',mul_zero,zero_add,add_zero,
      real_inner_self_eq_norm_sq,hv]
    ring
  have hBound : |⟪u,T u⟫| ≤ ‖T‖*‖u‖^2 := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖u‖*‖T u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖*(‖T‖*‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hAdd := abs_add_le ⟪y,T y⟫ (-⟪u,T u⟫)
  rw [show ⟪y,T y⟫ + -⟪u,T u⟫ = ev*p^2 by rw [hQuad]; ring,abs_mul,abs_neg,
    abs_of_nonneg (sq_nonneg p),hEigenvalue] at hAdd
  have hMargin : (7/8 : ℝ)*‖y‖^2 ≤ p^2-‖u‖^2 := by
    linarith only [hNorm,hProjection]
  have hProd := mul_le_mul_of_nonneg_left hMargin (norm_nonneg T)
  linarith only [hAdd,hBound,hProd]

/-- The Rayleigh quotient detects at least seven eighths of the operator
norm throughout a ball of radius one fifth inside the ambient unit ball. -/
theorem exists_ball_goeQuadratic_ge_mul_operatorNorm {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
      ∀ y ∈ ball ((4/5 : ℝ) • v) (1/5),
        y ∈ ball 0 1 ∧ y ≠ 0 ∧
          (7/8 : ℝ)*‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill x)‖*‖y‖^2 ≤
            |goeQuadratic x y| := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill x)
  have hT : T.toLinearMap.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (symmetricFill_isHermitian x)
  obtain ⟨v,ev,hv,he,hEigenvalue⟩ := exists_eigenvector_abs_eq_opNorm hn x
  refine ⟨v,hv,fun y hy => ?_⟩
  have hy' : ‖y-(4/5 : ℝ) • v‖ < 1/5 := by simpa only [mem_ball,dist_eq_norm] using hy
  have hV : ‖(4/5 : ℝ) • v‖ = 4/5 := by
    rw [norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  have hyNorm : ‖y‖ < 1 := by
    have h := norm_add_le (y-(4/5 : ℝ) • v) ((4/5 : ℝ) • v)
    rw [sub_add_cancel,hV] at h
    linarith only [h,hy']
  have hyne : y ≠ 0 := by
    intro he0
    rw [he0,zero_sub,norm_neg,hV] at hy'
    norm_num at hy'
  refine ⟨by simpa only [mem_ball,dist_zero_right] using hyNorm,hyne,?_⟩
  exact abs_quadratic_observation_ge_of_ball T hT hv he hEigenvalue hy

end LevyProbe
