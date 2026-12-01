module

public import Gaussian.SchurFluctuationAveragingCancellation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Expand a product at every singleton site at once. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The alternating deletion difference at `D` from a base mask `S`. -/
def maskAlternatingDifference {J : Type*} [DecidableEq J] (F : Finset J → ℂ)
    (S D : Finset J) : ℂ :=
  ∑ V ∈ D.powerset, (-1 : ℂ)^V.card * F (S ∪ V)

private theorem maskAlternatingDifference_insert {J : Type*} [DecidableEq J]
    (F : Finset J → ℂ) (S D : Finset J) {b : J} (hb : b ∉ D) :
    maskAlternatingDifference F S (insert b D) =
      maskAlternatingDifference F S D - maskAlternatingDifference F (insert b S) D := by
  unfold maskAlternatingDifference
  rw [Finset.sum_powerset_insert hb,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro V hV
  have hv : b ∉ V := Finset.notMem_of_mem_powerset_of_notMem hV hb
  rw [Finset.card_insert_of_notMem hv,pow_succ,Finset.union_insert,Finset.insert_union]
  ring

/-- Delete an additional set of sites and recover the original value by
summing over the subsets on which deletion differences are taken. -/
theorem sum_maskAlternatingDifference_eq {J : Type*} [DecidableEq J]
    (F : Finset J → ℂ) (S Q : Finset J) :
    (∑ D ∈ Q.powerset, maskAlternatingDifference F (S ∪ (Q \ D)) D) = F S := by
  induction Q using Finset.induction_on with
  | empty => simp [maskAlternatingDifference]
  | insert b Q hb ih =>
      rw [Finset.sum_powerset_insert hb,← Finset.sum_add_distrib,← ih]
      apply Finset.sum_congr rfl
      intro D hD
      have hd : b ∉ D := Finset.notMem_of_mem_powerset_of_notMem hD hb
      have hMask : insert b Q \ insert b D = Q \ D := by
        ext a
        by_cases ha : a = b <;> simp [ha,hb]
      rw [Finset.insert_sdiff_of_notMem Q hd,hMask,Finset.union_insert,
        maskAlternatingDifference_insert F (S ∪ (Q \ D)) D hd]
      ring

/-- The total order of any family of differences covering the singleton sites
is at least the number of singleton sites. -/
theorem card_le_sum_card_of_siteCover {I J : Type*} [Fintype I] [DecidableEq J]
    (U : Finset J) (D : I → Finset J) (hCover : U ⊆ Finset.univ.biUnion D) :
    U.card ≤ ∑ a, (D a).card :=
  (Finset.card_le_card hCover).trans (Finset.card_biUnion_le)

/-- Expand a Schur product using differences at all singleton sites at once.
Only choices of difference subsets that together cover the singleton sites
survive conditional centering. -/
theorem integral_prod_gaussianSchurFluctuation_expand_singletonCover {n : ℕ}
    (u : UpperEntries n) (hu : ∀ a b, a ≠ b → symmetricFill u a b = 0)
    {s : ℝ} (hs : 0 ≤ s) (E η : ℝ) (hη : 0 < η)
    {I : Type*} [Fintype I] [DecidableEq I]
    (j : I → Fin n) (S : I → Finset (Fin n)) (conjugate : I → Bool)
    (U : Finset (Fin n))
    (hSingle : ∀ q ∈ U, ∃ a, j a = q ∧ ∀ b, b ≠ a → j b ≠ q) :
    let μ := gaussianFrom u s
    let Q (a : I) := U.erase (j a)
    let Z (a : I) (M : Finset (Fin n)) (y : UpperEntries n) :=
      if conjugate a then star (gaussianSchurFluctuation y s (j a) M E η)
      else gaussianSchurFluctuation y s (j a) M E η
    let Choices := (Fintype.piFinset fun a => (Q a).powerset).filter
      fun D => U ⊆ Finset.univ.biUnion D
    (∫ y, (∏ a, Z a (S a) y) ∂μ) =
      ∑ D ∈ Choices, ∫ y, (∏ a,
        maskAlternatingDifference (fun M => Z a M y) (S a ∪ (Q a \ D a)) (D a)) ∂μ := by
  classical
  intro μ Q Z Choices
  let T := Fintype.piFinset fun a => (Q a).powerset
  let base (D : I → Finset (Fin n)) (a : I) := S a ∪ (Q a \ D a)
  let term (D : I → Finset (Fin n)) (y : UpperEntries n) :=
    ∏ a, maskAlternatingDifference (fun M => Z a M y) (base D a) (D a)
  let innerChoice (D : I → Finset (Fin n)) := Fintype.piFinset fun a => (D a).powerset
  let coeff (V : I → Finset (Fin n)) : ℂ := ∏ a, (-1 : ℂ)^(V a).card
  let inner (D V : I → Finset (Fin n)) (y : UpperEntries n) :=
    coeff V * ∏ a, Z a (base D a ∪ V a) y
  have hInnerInt (D V : I → Finset (Fin n)) : Integrable (inner D V) μ :=
    (integrable_prod_gaussianSchurFluctuation u s E η hη Finset.univ j
      (fun a => base D a ∪ V a) conjugate).const_mul _
  have hTermExpansion (D : I → Finset (Fin n)) (y : UpperEntries n) :
      term D y = ∑ V ∈ innerChoice D, inner D V y := by
    simp only [term,maskAlternatingDifference]
    rw [Finset.prod_univ_sum]
    simp only [innerChoice,inner,coeff,Finset.prod_mul_distrib]
  have hTermInt (D : I → Finset (Fin n)) : Integrable (term D) μ := by
    rw [funext (hTermExpansion D)]
    exact integrable_finsetSum _ (fun V _ => hInnerInt D V)
  have hExpand (y : UpperEntries n) : (∏ a, Z a (S a) y) = ∑ D ∈ T, term D y := by
    calc
      _ = ∏ a, ∑ D ∈ (Q a).powerset,
          maskAlternatingDifference (fun M => Z a M y) (S a ∪ (Q a \ D)) D := by
        exact Finset.prod_congr rfl fun a _ =>
          (sum_maskAlternatingDifference_eq (fun M => Z a M y) (S a) (Q a)).symm
      _ = _ := Finset.prod_univ_sum _ _
  have hZero (D : I → Finset (Fin n)) (hD : ¬ U ⊆ Finset.univ.biUnion D) :
      (∫ y, term D y ∂μ) = 0 := by
    obtain ⟨q,hq,hMiss⟩ := Finset.not_subset.mp hD
    obtain ⟨a,ha,hUniq⟩ := hSingle q hq
    have hAvoid (b : I) : q ∉ D b := fun hb =>
      hMiss (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hb⟩)
    have hDeletes (V : I → Finset (Fin n)) (b : I) (hb : b ≠ a) :
        j a ∈ base D b ∪ V b := by
      rw [ha]
      apply Finset.mem_union_left
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨Ne.symm (hUniq b hb),hq⟩,hAvoid b⟩)
    simp_rw [hTermExpansion]
    rw [integral_finsetSum _ (fun V _ => hInnerInt D V)]
    apply Finset.sum_eq_zero
    intro V _
    unfold inner
    rw [integral_const_mul]
    have h := integral_prod_gaussianSchurFluctuation_eq_zero_of_singleton u hu hs E η hη
      Finset.univ j (fun b => base D b ∪ V b) conjugate a (Finset.mem_univ _)
      (fun b _ hb => by rw [ha]; exact hUniq b hb)
      (fun b _ hb => hDeletes V b hb)
    change (∫ y, (∏ b, Z b (base D b ∪ V b) y) ∂μ) = 0 at h
    rw [h,mul_zero]
  change (∫ y, (∏ a, Z a (S a) y) ∂μ) =
    ∑ D ∈ T.filter (fun D => U ⊆ Finset.univ.biUnion D), ∫ y, term D y ∂μ
  simp_rw [hExpand]
  rw [integral_finsetSum _ (fun D _ => hTermInt D),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro D _
  split_ifs with hD
  · rfl
  · exact hZero D hD

end LevyProbe
