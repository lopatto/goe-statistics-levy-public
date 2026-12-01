module

public import Gaussian.GOEOddHermitePartition
import Gaussian.GOEAtomDeterminant
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-! Inserting real atoms in the odd oscillator measure leaves the added
coordinate unchanged and updates the augmented skew matrix by the same atom block. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory TauCeti
open scoped BigOperators ENNReal Matrix NNReal

namespace LevyProbe

/-- The sign primitive on the real line has value one in the added-coordinate slot. -/
def goeExtendedHermitePrimitive (n : ℕ) (i : Fin (n + 1)) (x : ℝ) : ℝ :=
  Fin.lastCases 1 (fun j => hermiteSignPrimitive j x) i

@[simp] theorem goeExtendedHermitePrimitive_castSucc (n : ℕ) (i : Fin n) (x : ℝ) :
    goeExtendedHermitePrimitive n i.castSucc x = hermiteSignPrimitive i x := by
  simp [goeExtendedHermitePrimitive]

@[simp] theorem goeExtendedHermitePrimitive_last (n : ℕ) (x : ℝ) :
    goeExtendedHermitePrimitive n (Fin.last n) x = 1 := by
  simp [goeExtendedHermitePrimitive]

theorem hasDerivAt_goeExtendedHermitePrimitive (n : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    HasDerivAt (goeExtendedHermitePrimitive n i) (goeExtendedHermite n i (x : WithTop ℝ)) x := by
  induction i using Fin.lastCases with
  | last =>
    rw [funext (goeExtendedHermitePrimitive_last n), goeExtendedHermite_last_coe]
    exact hasDerivAt_const x 1
  | cast i =>
    rw [funext (goeExtendedHermitePrimitive_castSucc n i), goeExtendedHermite_castSucc_coe]
    exact hasDerivAt_hermiteSignPrimitive i x

/-- The values and sign primitives at each real atom in the extended basis. -/
def goeExtendedAtomFeatures {k : ℕ} (n : ℕ) (a : Fin k → ℝ) :
    Matrix (Fin (n + 1)) (Fin k ⊕ Fin k) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => goeExtendedHermite n i (a j : WithTop ℝ))
    (fun j => goeExtendedHermitePrimitive n i (a j))

@[simp] theorem goeExtendedAtomFeatures_castSucc {n k : ℕ} (a : Fin k → ℝ) (i : Fin n)
    (u : Fin k ⊕ Fin k) : goeExtendedAtomFeatures n a i.castSucc u = goeAtomHermiteFeatures n a i u := by
  rcases u with (u | u) <;> simp [goeExtendedAtomFeatures, goeAtomHermiteFeatures]

@[simp] theorem goeExtendedAtomFeatures_last {n k : ℕ} (a : Fin k → ℝ) (u : Fin k ⊕ Fin k) :
    goeExtendedAtomFeatures n a (Fin.last n) u = Sum.elim (fun _ => 0) (fun _ => 1) u := by
  rcases u with (u | u) <;> simp [goeExtendedAtomFeatures]

private theorem transpose_goeAtomUpdate {k : ℕ} (a : Fin k → ℝ) (t : ℝ) :
    (goeAtomUpdate a t)ᵀ = -goeAtomUpdate a t := by
  ext i j
  rcases i with (i | i) <;> rcases j with (j | j)
  · simp only [Matrix.transpose_apply, goeAtomUpdate, Matrix.fromBlocks_apply₁₁,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, goeAtomSigns, Matrix.of_apply]
    rw [goeKernelSign_swap]
    ring
  · simp [goeAtomUpdate, Matrix.one_apply, eq_comm]
  · simp [goeAtomUpdate, Matrix.one_apply, eq_comm]
  · simp [goeAtomUpdate]

private theorem goeExtendedAtomUpdate_castSucc_castSucc {n k : ℕ} (a : Fin k → ℝ) (t : ℝ)
    (i j : Fin n) :
    (goeExtendedAtomFeatures n a * goeAtomUpdate a t * (goeExtendedAtomFeatures n a)ᵀ)
      i.castSucc j.castSucc =
    (goeAtomHermiteFeatures n a * goeAtomUpdate a t * (goeAtomHermiteFeatures n a)ᵀ) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, goeExtendedAtomFeatures_castSucc]

private theorem goeExtendedAtomUpdate_castSucc_last {n k : ℕ} (a : Fin k → ℝ) (t : ℝ) (i : Fin n) :
    (goeExtendedAtomFeatures n a * goeAtomUpdate a t * (goeExtendedAtomFeatures n a)ᵀ)
      i.castSucc (Fin.last n) = t * ∑ j, hermiteFunction i (a j) := by
  let Q := goeAtomUpdate a t
  let r : Fin k ⊕ Fin k → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hL (u : Fin k ⊕ Fin k) : (Q *ᵥ r) u = Sum.elim (fun _ => t) (fun _ => 0) u := by
    rcases u with (u | u)
    · simp [Q, r, Matrix.mulVec, dotProduct, goeAtomUpdate, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Q, r, Matrix.mulVec, dotProduct, goeAtomUpdate, Fintype.sum_sum_type]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
  have hEntry (u : Fin k ⊕ Fin k) :
      (goeAtomUpdate a t * (goeExtendedAtomFeatures n a)ᵀ) u (Fin.last n) = (Q *ᵥ r) u := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, goeExtendedAtomFeatures_last, Matrix.mulVec, dotProduct]
    rfl
  simp only [hEntry, hL, goeExtendedAtomFeatures_castSucc, Sum.elim_inl, Sum.elim_inr,
    mul_zero, Finset.sum_const_zero, add_zero, goeAtomHermiteFeatures, Matrix.of_apply, ← Finset.sum_mul,
    mul_comm t]

/-- `universalityperturbation2`: the atomic low-rank update for the augmented
odd skew moment, with the last column given by the marked sum of Hermite values. -/
theorem goeExtendedSkewMoment_atom_eq_update {k : ℕ} (n : ℕ) (a : Fin k → ℝ) (t : ℝ≥0) :
    goeExtendedSkewMoment n (goeAtomMeasure a t) =
      goeExtendedSkewMoment n volume +
        goeExtendedAtomFeatures n a * goeAtomUpdate a t * (goeExtendedAtomFeatures n a)ᵀ := by
  let P := goeExtendedAtomFeatures n a
  let Q := goeAtomUpdate a t
  let G := P * Q * Pᵀ
  have hG : Gᵀ = -G := by
    simp only [G, Q, Matrix.transpose_mul, Matrix.transpose_transpose, transpose_goeAtomUpdate,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hGswap (i j : Fin (n + 1)) : G j i = -G i j :=
    congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => A i j) hG
  have hInt (i : Fin n) : Integrable (hermiteFunction i) (goeAtomMeasure a t) := by
    unfold goeAtomMeasure
    exact (integrable_hermiteFunction i).add_measure (integrable_finsetSum_measure.2 fun j _ =>
      (integrable_dirac (eNorm_lt_top : ‖hermiteFunction i (a j)‖ₑ < ∞)).smul_measure ENNReal.coe_ne_top)
  have hVol (i : Fin n) : Integrable (hermiteFunction i) := integrable_hermiteFunction i
  have hReal (i j : Fin n) :
      goeExtendedSkewMoment n (goeAtomMeasure a t) i.castSucc j.castSucc =
        goeExtendedSkewMoment n volume i.castSucc j.castSucc + G i.castSucc j.castSucc := by
    rw [goeExtendedSkewMoment_castSucc_castSucc n _ hInt, goeExtendedSkewMoment_castSucc_castSucc n _ hVol]
    change goeAtomHermiteSkewMoment n a t i j = hermiteSkewMomentMatrix n i j + G i.castSucc j.castSucc
    rw [show G i.castSucc j.castSucc = _ from goeExtendedAtomUpdate_castSucc_castSucc a t i j,
      goeAtomHermiteSkewMoment_eq_update, Matrix.add_apply]
  have hMixed (i : Fin n) :
      goeExtendedSkewMoment n (goeAtomMeasure a t) i.castSucc (Fin.last n) =
        goeExtendedSkewMoment n volume i.castSucc (Fin.last n) + G i.castSucc (Fin.last n) := by
    rw [goeExtendedSkewMoment_castSucc_last n _ hInt, goeExtendedSkewMoment_castSucc_last n _ hVol,
      integral_goeAtomMeasure a t (hVol i)]
    rw [show G i.castSucc (Fin.last n) = _ from goeExtendedAtomUpdate_castSucc_last a t i]
  ext i j
  change goeExtendedSkewMoment n (goeAtomMeasure a t) i j = goeExtendedSkewMoment n volume i j + G i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [goeExtendedSkewMoment_diag, zero_add]
      linarith only [hGswap (Fin.last n) (Fin.last n)]
    | cast j =>
      rw [goeExtendedSkewMoment_swap n (goeAtomMeasure a t) j.castSucc (Fin.last n), hMixed j,
        goeExtendedSkewMoment_swap n volume j.castSucc (Fin.last n), hGswap j.castSucc (Fin.last n)]
      ring
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact hMixed i
    | cast j => exact hReal i j

end LevyProbe
