module

public import Gaussian.GOELaplace
public import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.GroupTheory.Perm.Inversion

/-! The signed Laplace expansion for the Vandermonde sum in GOE decimation. -/

@[expose] public section

noncomputable section

open Equiv Matrix Set Set.powersetCard
open scoped BigOperators

namespace LevyProbe

/-- A subtuple in the increasing order of the selected indices. -/
def sortedSubtuple {r k : ℕ} (x : Fin r → ℝ) (I : powersetCard (Fin r) k) : Fin k → ℝ :=
  x ∘ ofFinEmbEquiv.symm I

private theorem signed_subset_sign {m n : ℕ} (I : powersetCard (Fin (m + n)) m)
    (J : powersetCard (Fin (m + n)) n) (hIJ : Disjoint I.val J.val) :
    ((Set.powersetCard.sign I : ℤ) : ℝ) *
      (∏ j : Fin n, (-1 : ℝ) ^ ((ofFinEmbEquiv.symm J j).val)) =
      (-1 : ℝ) ^ ((∑ j : Fin (m + n), j.val) + ∑ i : Fin m, i.val) := by
  let r := m + n
  have hcard : r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
  let U := Set.powersetCard.disjUnion hIJ
  have hu : U.val = Finset.univ := Finset.eq_univ_of_card _ (by simpa only [Fintype.card_fin] using (powersetCard.mem_iff.mp U.prop))
  have uId (i : Fin r) : ((orderIsoOfFin U i) : Fin r) = i := by
    have h := Finset.orderEmbOfFin_unique U.prop (f := id) (by simp [hu]) strictMono_id
    exact (congrFun h i).symm
  let σ := Set.powersetCard.permOfDisjoint hIJ
  let e : Fin m ⊕ Fin n ≃ Fin r := finSumFinEquiv.trans σ
  have hinl (i : Fin m) : e (.inl i) = ofFinEmbEquiv.symm I i := by
    let y : U.val := Equiv.Finset.disjUnionEquiv I.val J.val hIJ (.inl (orderIsoOfFin I i))
    have h := (orderIsoOfFin U).apply_symm_apply y
    have hy : (y : Fin r) = (orderIsoOfFin U).symm y :=
      (congrArg (fun z : U.val => (z : Fin r)) h).symm.trans (uId _)
    have heq : e (.inl i) = (orderIsoOfFin U).symm y := by
      simp only [e, σ, Set.powersetCard.permOfDisjoint, Equiv.trans_apply, Equiv.symm_apply_apply, y, U]
      rfl
    exact heq.trans hy.symm
  have hinr (j : Fin n) : e (.inr j) = ofFinEmbEquiv.symm J j := by
    let y : U.val := Equiv.Finset.disjUnionEquiv I.val J.val hIJ (.inr (orderIsoOfFin J j))
    have h := (orderIsoOfFin U).apply_symm_apply y
    have hy : (y : Fin r) = (orderIsoOfFin U).symm y :=
      (congrArg (fun z : U.val => (z : Fin r)) h).symm.trans (uId _)
    have heq : e (.inr j) = (orderIsoOfFin U).symm y := by
      simp only [e, σ, Set.powersetCard.permOfDisjoint, Equiv.trans_apply, Equiv.symm_apply_apply, y, U]
      rfl
    exact heq.trans hy.symm
  have hleft : StrictMono (e ∘ Sum.inl) := by
    change StrictMono (fun i => e (.inl i))
    simp_rw [hinl]
    exact (ofFinEmbEquiv.symm I).strictMono
  have hright : StrictMono (e ∘ Sum.inr) := by
    change StrictMono (fun j => e (.inr j))
    simp_rw [hinr]
    exact (ofFinEmbEquiv.symm J).strictMono
  have hσ := TauCeti.sign_shuffle (show m + n = r by rfl) e hleft hright
  have he : ((finSumFinEquiv.trans (finCongr (show m+n = r by rfl))).symm.trans e) = σ := by
    ext i
    simp [e, r]
  rw [he] at hσ
  have hiSign : Set.powersetCard.sign I = σ.sign :=
    powersetCard.sign_eq_permOfDisjoint_sign hcard I J hIJ
  have hrSign := congrArg (fun a : ℤˣ => ((a : ℤ) : ℝ)) hσ
  rw [hiSign]
  simp only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hrSign
  rw [hrSign, Finset.prod_pow_eq_pow_sum, ← pow_add]
  simp_rw [← hinr]
  have hs : (∑ i : Fin m, (e (.inl i)).val) + (∑ j : Fin n, (e (.inr j)).val) =
      ∑ k : Fin (m + n), k.val := by
    simpa only [Fintype.sum_sum_type] using (Equiv.sum_comp e (fun i : Fin (m + n) => i.val))
  congr 1
  rw [← hs]
  ac_rfl

/-- First a monomial block, then a monomial block with successive row signs alternating. -/
def signedVandermondeMatrix {m n : ℕ} (x : Fin (m + n) → ℝ) : Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  appendColumns (Matrix.of fun (i : Fin (m + n)) (j : Fin m) => (x i) ^ j.val)
    (Matrix.of fun (i : Fin (m + n)) (j : Fin n) => (-1 : ℝ) ^ i.val * (x i) ^ j.val)

/-- The signed Vandermonde matrix determinant has the same sign on every complementary minor. -/
theorem det_signedVandermonde_eq_signed_sum {m n : ℕ} (x : Fin (m + n) → ℝ) :
    (signedVandermondeMatrix (m := m) (n := n) x).det =
      (-1 : ℝ) ^ ((∑ j : Fin (m + n), j.val) + ∑ i : Fin m, i.val) *
      ∑ I : powersetCard (Fin (m + n)) m, (Matrix.vandermonde (sortedSubtuple x I)).det *
        (Matrix.vandermonde (sortedSubtuple x (powersetCard.compl (by simp [Nat.add_comm] :
          n + m = Fintype.card (Fin (m + n))) I))).det := by
  classical
  rw [signedVandermondeMatrix, det_appendColumns_eq_sum_complement_minors, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  let J := powersetCard.compl (by simp [Nat.add_comm] : n + m = Fintype.card (Fin (m+n))) I
  have hIJ : Disjoint I.val J.val :=
    ((powersetCard.disjoint_iff_eq_compl (by simp [Nat.add_comm] : n + m = Fintype.card (Fin (m+n)))).2
      (rfl : J = _)).symm
  have hA : (Matrix.of fun (i : Fin (m + n)) (j : Fin m) => x i ^ j.val).submatrix
      (ofFinEmbEquiv.symm I) id = Matrix.vandermonde (sortedSubtuple x I) := rfl
  have hB : ((Matrix.of fun (i : Fin (m + n)) (j : Fin n) => (-1 : ℝ) ^ i.val * (x i) ^ j.val).submatrix
      (ofFinEmbEquiv.symm J) id).det = (∏ j : Fin n, (-1 : ℝ) ^ (ofFinEmbEquiv.symm J j).val) *
      (Matrix.vandermonde (sortedSubtuple x J)).det := by
    exact Matrix.det_mul_column (fun j : Fin n => (-1 : ℝ) ^ (ofFinEmbEquiv.symm J j).val)
      (Matrix.vandermonde (sortedSubtuple x J))
  rw [hA, hB]
  have hS := signed_subset_sign I J hIJ
  calc
    _ = (((Set.powersetCard.sign I : ℤ) : ℝ) * ∏ j : Fin n, (-1 : ℝ) ^ (ofFinEmbEquiv.symm J j).val) *
        ((Matrix.vandermonde (sortedSubtuple x I)).det * (Matrix.vandermonde (sortedSubtuple x J)).det) := by ring
    _ = _ := by rw [hS]

end LevyProbe
