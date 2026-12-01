module

public import Gaussian.GOEOddHermiteAtomLimit
public import Gaussian.GOEOddHermiteInverse
import Gaussian.GOEHermiteSkewMatrix

/-! Express the mixed odd feature Gram in terms of the projection and the
single boundary correction. -/

@[expose] public section

noncomputable section

open Equiv Matrix MeasureTheory TauCeti
open scoped BigOperators Matrix

namespace LevyProbe

/-- The inverse skew form on two feature vectors in odd size. -/
def goeOddHermiteBilinear (p : ℕ) (v w : Fin (p + 2) → ℝ) : ℝ :=
  v ⬝ᵥ ((goeExtendedSkewMoment (p + 1) volume)⁻¹ *ᵥ w)

theorem goeOddHermiteBilinear_eq_sum (p : ℕ) (v w : Fin (p + 2) → ℝ) :
    goeOddHermiteBilinear p v w =
      ∑ i, ∑ j, v i * (goeExtendedSkewMoment (p + 1) volume)⁻¹ i j * w j := by
  simp only [goeOddHermiteBilinear, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem goeOddHermiteBilinear_swap {p : ℕ} (hp : Even p) (v w : Fin (p + 2) → ℝ) :
    goeOddHermiteBilinear p w v = -goeOddHermiteBilinear p v w := by
  let A := goeExtendedSkewMoment (p + 1) volume
  have hA : Aᵀ = -A := by
    ext i j
    exact goeExtendedSkewMoment_swap _ _ _ _
  have hInv : (A⁻¹)ᵀ = -A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    apply Matrix.inv_eq_right_inv
    rw [hA, neg_mul_neg, Matrix.mul_nonsing_inv _ (goeExtendedSkewMoment_volume_det_isUnit hp)]
  rw [goeOddHermiteBilinear_eq_sum, goeOddHermiteBilinear_eq_sum, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg (fun B : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ => B i j) hInv
  change A⁻¹ j i = -A⁻¹ i j at h
  change w j * A⁻¹ j i * v i = -(v i * A⁻¹ i j * w j)
  rw [h]
  ring

private theorem goeOddHermiteBilinear_reindex {p : ℕ} (hp : Even p)
    (v w : Fin (p + 2) → ℝ) :
    goeOddHermiteBilinear p v w =
      (v ∘ goeOddHermiteOrder p) ⬝ᵥ
        ((oddHermiteAugmentedSkewMoment p)⁻¹ *ᵥ (w ∘ goeOddHermiteOrder p)) := by
  let e := goeOddHermiteOrder p
  let A := goeExtendedSkewMoment (p + 1) volume
  have h : (A⁻¹).submatrix e e = (oddHermiteAugmentedSkewMoment p)⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv, goeExtendedSkewMoment_volume_eq_augmented hp]
  change v ⬝ᵥ (A⁻¹ *ᵥ w) = (v ∘ e) ⬝ᵥ ((oddHermiteAugmentedSkewMoment p)⁻¹ *ᵥ (w ∘ e))
  rw [← h]
  unfold dotProduct
  rw [← e.sum_comp (fun i => v i * (A⁻¹ *ᵥ w) i)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold Matrix.mulVec dotProduct
  rw [← e.sum_comp (fun j => A⁻¹ (e i) j * w j)]
  rfl

/-- The mixed Gram block before expressing it in oscillator coordinates. -/
def goeOddMomentS (p : ℕ) (x y : ℝ) : ℝ :=
  -goeOddHermiteBilinear p (fun i => goeExtendedHermite (p + 1) i (x : WithTop ℝ))
    (fun j => goeExtendedHermitePrimitive (p + 1) j y)

/-- `universalityperturbation2`: the odd scalar block is the Hermite projection
and the last even Hermite function times the odd primitive plus the normalization. -/
theorem goeOddMomentS_eq_projection_add {p : ℕ} (hp : Even p) (x y : ℝ) :
    goeOddMomentS p x y =
      (∑ j ∈ Finset.range p, hermiteFunction j x * hermiteFunction j y) +
      hermiteFunction p x * (Real.sqrt ((p : ℝ) / 2) * hermiteSignPrimitive (p - 1) y +
        (∫ z, hermiteFunction p z)⁻¹) := by
  let e := goeOddHermiteOrder p
  let v (i : Fin p) := hermiteFunction i x
  let w (i : Fin p) := hermiteSignPrimitive i y
  let v' : Fin 2 → ℝ := ![hermiteFunction p x, 0]
  let w' : Fin 2 → ℝ := ![hermiteSignPrimitive p y, 1]
  let D := hermiteDerivativeMatrix p
  let E := goeOddHermiteBoundaryColumn p
  let J := goeOddHermiteTailInverse p
  let t := ∫ z, hermiteFunction p z
  have hv : (fun i => goeExtendedHermite (p + 1) i (x : WithTop ℝ)) ∘ e = Sum.elim v v' := by
    funext i
    rcases i with (i | i)
    · change goeExtendedHermite (p + 1) i.castSucc.castSucc (x : WithTop ℝ) = v i
      simp [v]
    · fin_cases i
      · change goeExtendedHermite (p + 1) (Fin.last p).castSucc (x : WithTop ℝ) = _
        simp [v']
      · change goeExtendedHermite (p + 1) (Fin.last (p + 1)) (x : WithTop ℝ) = _
        simp [v']
  have hw : (fun i => goeExtendedHermitePrimitive (p + 1) i y) ∘ e = Sum.elim w w' := by
    funext i
    rcases i with (i | i)
    · change goeExtendedHermitePrimitive (p + 1) i.castSucc.castSucc y = w i
      simp [w]
    · fin_cases i
      · change goeExtendedHermitePrimitive (p + 1) (Fin.last p).castSucc y = _
        simp [w']
      · change goeExtendedHermitePrimitive (p + 1) (Fin.last (p + 1)) y = _
        simp [w']
  have hD : -(v ⬝ᵥ (D *ᵥ w)) = goeHermiteS p x y := by
    by_cases hn : 0 < p
    · rw [← hermiteSkewMomentS_eq_goeHermiteS hn hp, hermiteSkewMomentS,
        inv_hermiteSkewMomentMatrix hp]
      simp only [v, w, D, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    · have h0 : p = 0 := by omega
      subst p
      simp [goeHermiteS, dotProduct]
  have hE (i : Fin p) : (E *ᵥ w') i = goeOddHermiteBoundary p i * hermiteSignPrimitive p y := by
    simp [Matrix.mulVec, dotProduct, E, goeOddHermiteBoundaryColumn, w']
  have hVE : v ⬝ᵥ (E *ᵥ w') = Real.sqrt ((p : ℝ) / 2) * hermiteFunction (p - 1) x *
      hermiteSignPrimitive p y := by
    unfold dotProduct
    simp_rw [hE, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    simpa only [v, mul_comm] using sum_goeOddHermiteBoundary_mul p (fun j => hermiteFunction j x)
  have hLeft : ((-Eᵀ) *ᵥ w) 0 = -(Real.sqrt ((p : ℝ) / 2) * hermiteSignPrimitive (p - 1) y) := by
    simp only [E, Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.transpose_apply,
      goeOddHermiteBoundaryColumn, Matrix.of_apply, ite_true, neg_mul, Finset.sum_neg_distrib, w]
    rw [sum_goeOddHermiteBoundary_mul p (fun j => hermiteSignPrimitive j y)]
  have hRight : (J *ᵥ w') 0 = -t⁻¹ := by
    simp [J, goeOddHermiteTailInverse, w', t, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hTail : v' ⬝ᵥ ((-Eᵀ) *ᵥ w + J *ᵥ w') =
      -(hermiteFunction p x * (Real.sqrt ((p : ℝ) / 2) * hermiteSignPrimitive (p - 1) y + t⁻¹)) := by
    simp [dotProduct, Fin.sum_univ_two, v', hLeft, hRight]
    ring
  unfold goeOddMomentS
  rw [goeOddHermiteBilinear_reindex hp]
  change -(((fun i => goeExtendedHermite (p + 1) i (x : WithTop ℝ)) ∘ e) ⬝ᵥ
    ((oddHermiteAugmentedSkewMoment p)⁻¹ *ᵥ ((fun j => goeExtendedHermitePrimitive (p + 1) j y) ∘ e))) = _
  rw [hv, hw, inv_oddHermiteAugmentedSkewMoment_eq_boundary hp]
  change -(Sum.elim v v' ⬝ᵥ (Matrix.fromBlocks D E (-Eᵀ) J *ᵥ Sum.elim w w')) = _
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, dotProduct_add, hVE, hTail]
  rw [show v ⬝ᵥ (D *ᵥ w) = -goeHermiteS p x y from (neg_eq_iff_eq_neg.mp hD)]
  unfold goeHermiteS
  rw [← hermiteSignPrimitive_eq_primitive_of_even hp y]
  dsimp only [t]
  ring

end LevyProbe
