module

public import Gaussian.SchurFluctuationAveragingNormalizedBlock
public import Gaussian.SchurFluctuationAveragingBlock
import Gaussian.SchurWickConditioning

/-! The Ward scale and normalized off-diagonal correlations control the
factors in a masked Schur block correction. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace LevyProbe

/-- Phase of a diagonal entry used to normalize a Schur block. -/
def schurPivotPhase {J I : Type*} (A : Matrix J J ℂ) (v : I → J) (i : I) : ℂ :=
  A (v i) (v i)/(‖A (v i) (v i)‖ : ℂ)

/-- Columns of the pivot resolvent divided by the square root of their
diagonal norm. -/
def normalizedSchurColumns {J I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix J J ℂ) (v : I → J) : Matrix J I ℂ :=
  A.submatrix id v * diagonal (fun i => ((Real.sqrt ‖A (v i) (v i)‖ : ℝ) : ℂ)⁻¹)

/-- The normalized pivot resolvent written as the identity minus a matrix
whose diagonal vanishes. -/
def normalizedSchurPerturbation {J I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix J J ℂ) (v : I → J) : Matrix I I ℂ :=
  1 - diagonal (fun i => (((Real.sqrt ‖A (v i) (v i)‖ : ℝ) : ℂ)*schurPivotPhase A v i)⁻¹) *
    A.submatrix v v * diagonal (fun i => ((Real.sqrt ‖A (v i) (v i)‖ : ℝ) : ℂ)⁻¹)

theorem norm_schurPivotPhase_eq_one {J I : Type*} (A : Matrix J J ℂ) (v : I → J) (i : I)
    (hA : A (v i) (v i) ≠ 0) : ‖schurPivotPhase A v i‖ = 1 := by
  unfold schurPivotPhase
  rw [norm_div,Complex.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hA)]

theorem normalizedSchurPerturbation_diag {J I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix J J ℂ) (v : I → J) (i : I) (hA : A (v i) (v i) ≠ 0) :
    normalizedSchurPerturbation A v i i = 0 := by
  let a := A (v i) (v i)
  let h : ℂ := Real.sqrt ‖a‖
  let d := schurPivotPhase A v i
  have h₀ : h ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((Real.sqrt_pos.mpr (norm_pos_iff.mpr hA)).ne')
  have hd : d ≠ 0 := by
    have h := norm_schurPivotPhase_eq_one A v i hA
    change ‖d‖ = 1 at h
    intro e
    rw [e,norm_zero] at h
    norm_num at h
  have hSq : h^2 = (‖a‖ : ℂ) := by
    unfold h
    rw [← Complex.ofReal_pow,Real.sq_sqrt (norm_nonneg a)]
  have hProd : (h*d)*h = a := by
    calc
      _ = h^2*d := by ring
      _ = _ := by
        rw [hSq]
        change (‖a‖ : ℂ)*(a/(‖a‖ : ℂ)) = a
        rw [← mul_div_assoc,mul_comm (‖a‖ : ℂ) a]
        exact mul_div_cancel_right₀ a (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hA))
  unfold normalizedSchurPerturbation
  simp only [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.submatrix_apply]
  change 1 - (h*d)⁻¹*a*h⁻¹ = 0
  have hOne : (h*d)⁻¹*a*h⁻¹ = 1 := by
    calc
      _ = ((h*d)⁻¹*(h*d))*(h*h⁻¹) := by
        rw [← hProd]
        ring
      _ = _ := by rw [inv_mul_cancel₀ (mul_ne_zero h₀ hd),mul_inv_cancel₀ h₀,one_mul]
  rw [hOne,sub_self]

theorem norm_normalizedSchurPerturbation_le {J I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix J J ℂ) (v : I → J) (i j : I)
    (hi : A (v i) (v i) ≠ 0) (hj : A (v j) (v j) ≠ 0) {θ : ℝ}
    (hθ : 0 ≤ θ)
    (hA : i ≠ j → ‖A (v i) (v j)‖ ≤ θ*Real.sqrt (‖A (v i) (v i)‖*‖A (v j) (v j)‖)) :
    ‖normalizedSchurPerturbation A v i j‖ ≤ θ := by
  by_cases hij : i = j
  · subst j
    rw [normalizedSchurPerturbation_diag A v i hi,norm_zero]
    exact hθ
  unfold normalizedSchurPerturbation
  simp only [Matrix.sub_apply,Matrix.one_apply_ne hij,zero_sub,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.submatrix_apply,norm_neg,norm_mul,norm_inv,norm_schurPivotPhase_eq_one A v i hi,mul_one,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  let a := Real.sqrt ‖A (v i) (v i)‖
  let b := Real.sqrt ‖A (v j) (v j)‖
  have ha : 0 < a := Real.sqrt_pos.mpr (norm_pos_iff.mpr hi)
  have hb : 0 < b := Real.sqrt_pos.mpr (norm_pos_iff.mpr hj)
  change a⁻¹*‖A (v i) (v j)‖*b⁻¹ ≤ θ
  calc
    _ = ‖A (v i) (v j)‖/(a*b) := by ring
    _ ≤ θ := by
      apply (div_le_iff₀ (mul_pos ha hb)).2
      simpa only [a,b,Real.sqrt_mul (norm_nonneg (A (v i) (v i)))] using hA hij

theorem sqrt_sum_norm_sq_normalizedSchurColumns_le {J I : Type*} [Fintype J]
    [Fintype I] [DecidableEq I] (A : Matrix J J ℂ) (v : I → J) (i : I)
    (hi : A (v i) (v i) ≠ 0) {η : ℝ} (hη : 0 < η)
    (hWard : (∑ j, ‖A j (v i)‖^2) ≤ ‖A (v i) (v i)‖/η) :
    Real.sqrt (∑ j, ‖normalizedSchurColumns A v j i‖^2) ≤ Real.sqrt η⁻¹ := by
  apply Real.sqrt_le_sqrt
  simp only [normalizedSchurColumns,Matrix.mul_diagonal,Matrix.submatrix_apply,id_eq]
  simp_rw [norm_mul,norm_inv,Complex.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow]
  rw [← Finset.sum_mul,inv_pow,Real.sq_sqrt (norm_nonneg _)]
  calc
    _ ≤ ‖A (v i) (v i)‖/η*(‖A (v i) (v i)‖)⁻¹ :=
      mul_le_mul_of_nonneg_right hWard (inv_nonneg.mpr (norm_nonneg _))
    _ = _ := by
      field_simp [hη.ne',norm_ne_zero_iff.mpr hi]

/-- The exact padded masked Schur correction uses common normalized factors
for every further deletion contained in the ambient set of pivots. -/
theorem excludedSchurCoefficient_sub_union_eq_normalized {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S T : Finset (Fin n)) (hTS : Disjoint T S) (hiT : i ∉ T)
    (E η : ℝ) (hη : 0 < η) (U : Finset (Fin n)) (hU : U ⊆ T) :
    let A := excludedSchurCoefficient y i S E η
    let v : T → {a : Fin n // a ≠ i} := fun j => ⟨j.val,fun e => hiT (e ▸ j.property)⟩
    let P := normalizedSchurColumns A v
    let K := normalizedSchurPerturbation A v
    let P' := Matrix.of fun a j => if j.val ∈ U then P a j else 0
    let K' := Matrix.of fun j l => if j.val ∈ U ∧ l.val ∈ U then K j l else 0
    let D := diagonal fun j => (schurPivotPhase A v j)⁻¹
    IsUnit (1-K').det ∧
      A-excludedSchurCoefficient y i (S ∪ U) E η = P'*(1-K')⁻¹*D*P'ᵀ := by
  intro A v P K P' K' D
  let e : U → T := fun j => ⟨j.val,hU j.property⟩
  have he : Function.Injective e := by
    intro a b hab
    exact Subtype.ext (congrArg (fun t : T => t.val) hab)
  have hm (j : T) : j.val ∈ U ↔ ∃ a : U, e a = j := by
    constructor
    · intro hj
      exact ⟨⟨j.val,hj⟩,Subtype.ext rfl⟩
    · rintro ⟨a,rfl⟩
      exact a.property
  have hNum (j : T) : A (v j) (v j) ≠ 0 := by
    have hj : j.val ∉ S := fun hs => Finset.disjoint_left.mp hTS j.property hs
    have hD : A (v j) (v j) = diagonalResolvent (zeroSites y (insert i S)) j E η := by
      simp [A,v,excludedSchurCoefficient,diagonalResolvent,hj]
    rw [hD]
    intro hz
    have hp := diagonalResolvent_im_pos (zeroSites y (insert i S)) j E η hη
    simp only [hz,Complex.zero_im,lt_self_iff_false] at hp
  have hSym (a b : {a : Fin n // a ≠ i}) : A a b = A b a :=
    excludedSchurCoefficient_symmetric y i S E η a b
  have hBlock :=
    excludedSchurCoefficient_sub_union_eq_block y i S U (hTS.mono_left hU)
      (fun hi => hiT (hU hi)) E η hη.ne'
  change IsUnit (A.submatrix (v ∘ e) (v ∘ e)).det ∧
    A-excludedSchurCoefficient y i (S ∪ U) E η =
      A.submatrix id (v ∘ e)*(A.submatrix (v ∘ e) (v ∘ e))⁻¹*A.submatrix (v ∘ e) id at hBlock
  have hn := normalized_block_inverse_sandwich A hSym v e he (fun j => j.val ∈ U) hm
    (fun j => (Real.sqrt ‖A (v j) (v j)‖ : ℂ)) (schurPivotPhase A v)
    (fun j => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hNum j))).ne')
    (fun j hz => by simpa [hz] using norm_schurPivotPhase_eq_one A v j (hNum j))
    hBlock.1
  change IsUnit (1-K').det ∧
    P'*(1-K')⁻¹*D*P'ᵀ =
      A.submatrix id (v ∘ e)*(A.submatrix (v ∘ e) (v ∘ e))⁻¹*A.submatrix (v ∘ e) id at hn
  exact ⟨hn.1,hBlock.2.trans hn.2.symm⟩

end LevyProbe
