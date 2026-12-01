module

public import Gaussian.GOESignedVandermonde
public import Gaussian.GOEDecimationCount

/-! The even/odd factorization of the signed Vandermonde determinant. -/

@[expose] public section

noncomputable section

open Equiv Matrix Set Set.powersetCard
open scoped BigOperators

namespace LevyProbe

/-- The increasing even-rank subtuple in the sum-indexed coordinates. -/
def evenRankSubtuple {n : ℕ} (x : Fin (n + (n + 1)) → ℝ) : Fin n → ℝ :=
  x ∘ Fin.cast (by omega : 2 * n + 1 = n + (n + 1)) ∘ evenRankEmbedding n

/-- The increasing odd-rank subtuple in the sum-indexed coordinates. -/
def oddRankSubtuple {n : ℕ} (x : Fin (n + (n + 1)) → ℝ) : Fin (n + 1) → ℝ :=
  x ∘ Fin.cast (by omega : 2 * n + 1 = n + (n + 1)) ∘ oddRankEmbedding n

private def firstColumnSelector (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix id Fin.castSucc

private theorem mul_firstColumnSelector {n : ℕ} {ι : Type*} (A : Matrix ι (Fin (n + 1)) ℝ) :
    A * firstColumnSelector n = A.submatrix id Fin.castSucc := by
  ext i j
  simp [firstColumnSelector, Matrix.mul_apply, Matrix.one_apply, mul_ite]

/-- The absolute determinant splits into the even- and odd-rank Vandermondes. -/
theorem abs_det_signedVandermonde_eq_rank_products {n : ℕ} (x : Fin (n + (n + 1)) → ℝ) :
    |(signedVandermondeMatrix (m := n) (n := n + 1) x).det| =
      (2 : ℝ) ^ n * |(Matrix.vandermonde (evenRankSubtuple x)).det| *
        |(Matrix.vandermonde (oddRankSubtuple x)).det| := by
  let e := (rankParityEquiv n).trans (finCongr (by omega : 2 * n + 1 = n + (n + 1)))
  let X := evenRankSubtuple x
  let Y := oddRankSubtuple x
  let A := Matrix.vandermonde X
  let B : Matrix (Fin n) (Fin (n + 1)) ℝ := Matrix.of fun i j => -(X i ^ j.val)
  let C : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of fun i j => Y i ^ j.val
  let D := Matrix.vandermonde Y
  let M := signedVandermondeMatrix (m := n) (n := n + 1) x
  have heven (i : Fin n) : (e (.inl i)).val = 2 * i.val + 1 := rfl
  have hodd (i : Fin (n + 1)) : (e (.inr i)).val = 2 * i.val := rfl
  have hsignEven (i : Fin n) : (-1 : ℝ) ^ (e (.inl i)).val = -1 := by
    rw [heven, pow_add, pow_mul]
    norm_num
  have hsignOdd (i : Fin (n + 1)) : (-1 : ℝ) ^ (e (.inr i)).val = 1 := by
    rw [hodd, pow_mul]
    norm_num
  have hX (i : Fin n) : x (e (.inl i)) = X i := rfl
  have hY (i : Fin (n + 1)) : x (e (.inr i)) = Y i := rfl
  have hM : M.submatrix e finSumFinEquiv = fromBlocks A B C D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [M, signedVandermondeMatrix, appendColumns, A, Matrix.vandermonde, hX]
      | inr j => simp [M, signedVandermondeMatrix, appendColumns, B, hX, hsignEven]
    | inr i =>
      cases j with
      | inl j => simp [M, signedVandermondeMatrix, appendColumns, C, hY]
      | inr j => simp [M, signedVandermondeMatrix, appendColumns, D, Matrix.vandermonde, hY, hsignOdd]
  let H : Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) ℝ :=
    fromBlocks (-(1 : Matrix (Fin n) (Fin n) ℝ)) 0 (firstColumnSelector n) 1
  have hAbsH : |H.det| = 1 := by
    simp [H, det_neg, Fintype.card_fin]
  have hB : B.submatrix id Fin.castSucc = -A := by ext i j; rfl
  have hD : D.submatrix id Fin.castSucc = C := by ext i j; rfl
  have hprod : fromBlocks A B C D * H = fromBlocks ((-2 : ℝ) • A) B 0 D := by
    unfold H
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero, zero_add, mul_firstColumnSelector, hB, hD, neg_add_cancel]
    congr 1
    ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have habs := Matrix.abs_det_submatrix_equiv_equiv e finSumFinEquiv M
  rw [hM] at habs
  change |M.det| = _
  rw [← habs, ← mul_one |(fromBlocks A B C D).det|, ← hAbsH, ← abs_mul, ← Matrix.det_mul, hprod,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_mul, abs_pow]
  norm_num [A, D, X, Y]

/-- A weakly increasing tuple has a nonnegative Vandermonde determinant. -/
theorem vandermonde_det_nonneg_of_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) :
    0 ≤ (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hx (Finset.mem_Ioi.mp hj).le)

/-- The Vandermonde sum over complementary subsets is the even/odd product times `2^n`. -/
theorem sum_complement_vandermonde_eq_rank_products {n : ℕ} {x : Fin (n + (n + 1)) → ℝ}
    (hx : Monotone x) :
    (∑ I : powersetCard (Fin (n + (n + 1))) n, (Matrix.vandermonde (sortedSubtuple x I)).det *
      (Matrix.vandermonde (sortedSubtuple x (powersetCard.compl (by simp [Nat.add_comm] :
        n + 1 + n = Fintype.card (Fin (n + (n + 1)))) I))).det) =
      (2 : ℝ) ^ n * (Matrix.vandermonde (evenRankSubtuple x)).det *
        (Matrix.vandermonde (oddRankSubtuple x)).det := by
  have h1 := abs_det_signedVandermonde_eq_rank_products x
  have h2 := det_signedVandermonde_eq_signed_sum (m := n) (n := n + 1) x
  rw [h2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
  have hX : Monotone (evenRankSubtuple x) := hx.comp (fun i j hij => by
    change 2 * i.val + 1 ≤ 2 * j.val + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hij) 1)
  have hY : Monotone (oddRankSubtuple x) := hx.comp (fun i j hij => by
    change 2 * i.val ≤ 2 * j.val
    exact Nat.mul_le_mul_left 2 hij)
  have hL : ∀ (I : powersetCard (Fin (n + (n + 1))) n),
      0 ≤ (Matrix.vandermonde (sortedSubtuple x I)).det *
        (Matrix.vandermonde (sortedSubtuple x (powersetCard.compl (by simp [Nat.add_comm] :
          n + 1 + n = Fintype.card (Fin (n + (n + 1)))) I))).det := by
    intro I
    exact mul_nonneg (vandermonde_det_nonneg_of_monotone (hx.comp (ofFinEmbEquiv.symm I).monotone))
      (vandermonde_det_nonneg_of_monotone (hx.comp (ofFinEmbEquiv.symm _).monotone))
  rwa [abs_of_nonneg (Finset.sum_nonneg (fun I _ => hL I)),
    abs_of_nonneg (vandermonde_det_nonneg_of_monotone hX),
    abs_of_nonneg (vandermonde_det_nonneg_of_monotone hY)] at h1

end LevyProbe
