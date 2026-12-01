module

public import Gaussian.SchurFluctuationAveragingSingletonCover
public import Gaussian.SchurFluctuationAveragingWeightedPatterns
import Mathlib.Data.Fintype.BigOperators

/-! Sum all surviving difference choices to obtain one gain per singleton site. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LevyProbe

/-- The actual singleton sites in a site word each have a unique label. -/
theorem exists_unique_label_of_singletonSite {I J : Type*} [Fintype I] [DecidableEq J]
    (f : I → J) {q : J} (hq : siteMultiplicity f q = 1) :
    ∃ a, f a = q ∧ ∀ b, b ≠ a → f b ≠ q := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hq
  refine ⟨a,?_,?_⟩
  · exact (Finset.mem_filter.mp (show a ∈ Finset.univ.filter (fun b => f b = q) by
      rw [ha]; exact Finset.mem_singleton_self _)).2
  · intro b hba hb
    apply hba
    have h : b ∈ Finset.univ.filter (fun c => f c = q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
    rwa [ha,Finset.mem_singleton] at h

/-- A product bound at the total mixed deletion order implies a factor of
`δ` for each singleton site after summation over all difference choices. -/
theorem norm_integral_prod_gaussianSchurFluctuation_le_of_mixedProducts {n : ℕ}
    (u : UpperEntries n) (hu : ∀ a b, a ≠ b → symmetricFill u a b = 0)
    {s : ℝ} (hs : 0 ≤ s) (E η : ℝ) (hη : 0 < η)
    {I : Type*} [Fintype I] [DecidableEq I]
    (j : I → Fin n) (S : I → Finset (Fin n)) (conjugate : I → Bool)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    let μ := gaussianFrom u s
    let U := ((Finset.univ.image j).filter fun q => siteMultiplicity j q = 1)
    let Q (a : I) := U.erase (j a)
    let Z (a : I) (M : Finset (Fin n)) (y : UpperEntries n) :=
      if conjugate a then star (gaussianSchurFluctuation y s (j a) M E η)
      else gaussianSchurFluctuation y s (j a) M E η
    (∀ D : I → Finset (Fin n), (∀ a, D a ⊆ Q a) → U ⊆ Finset.univ.biUnion D →
      ‖∫ y, (∏ a, maskAlternatingDifference (fun M => Z a M y) (S a ∪ (Q a \ D a)) (D a)) ∂μ‖ ≤
        B ^ Fintype.card I * δ ^ (∑ a, (D a).card)) →
    ‖∫ y, (∏ a, Z a (S a) y) ∂μ‖ ≤
      ((2 : ℝ) ^ Fintype.card I * B) ^ Fintype.card I * δ ^ singletonSiteCount j := by
  classical
  intro μ U Q Z hMixed
  let m := Fintype.card I
  let All := Fintype.piFinset fun a => (Q a).powerset
  let Choices := All.filter fun (D : I → Finset (Fin n)) => U ⊆ Finset.univ.biUnion D
  let term (D : I → Finset (Fin n)) := ∫ y,
    (∏ a, maskAlternatingDifference (fun M => Z a M y) (S a ∪ (Q a \ D a)) (D a)) ∂μ
  have hSingle (q : Fin n) (hq : q ∈ U) :
      ∃ a, j a = q ∧ ∀ b, b ≠ a → j b ≠ q :=
    exists_unique_label_of_singletonSite j (Finset.mem_filter.mp hq).2
  have hSubset : U ⊆ Finset.univ.image j := Finset.filter_subset _ _
  have hUCard : U.card ≤ m := (Finset.card_le_card hSubset).trans
    (Finset.card_image_le.trans_eq Finset.card_univ)
  have hChoice : Choices.card ≤ 2^(m*m) := by
    calc
      _ ≤ All.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = ∏ a, 2^(Q a).card := by
        simp only [All,Fintype.card_piFinset,Finset.card_powerset]
      _ ≤ ∏ _a : I, 2^m := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun a _ => Nat.pow_le_pow_right (by decide)
          ((Finset.card_le_card (Finset.erase_subset (j a) U)).trans hUCard))
      _ = _ := by simp [← pow_mul,m]
  have hExpand : (∫ y, (∏ a, Z a (S a) y) ∂μ) = ∑ D ∈ Choices, term D :=
    integral_prod_gaussianSchurFluctuation_expand_singletonCover u hu hs E η hη
      j S conjugate U hSingle
  rw [hExpand]
  refine (norm_sum_le _ _).trans ?_
  change _ ≤ ((2 : ℝ)^m * B)^m * δ^U.card
  calc
    _ ≤ ∑ _D ∈ Choices, B^m * δ^U.card := by
      apply Finset.sum_le_sum
      intro D hD
      obtain ⟨hAll,hCover⟩ := Finset.mem_filter.mp hD
      have hEach (a : I) : D a ⊆ Q a :=
        Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hAll a)
      have hOrders := card_le_sum_card_of_siteCover U D hCover
      refine (hMixed D hEach hCover).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ hδ₁ hOrders) (pow_nonneg hB _)
    _ = (Choices.card : ℝ) * (B^m * δ^U.card) := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ)^(m*m) * (B^m * δ^U.card) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hChoice) (by positivity)
    _ = ((2 : ℝ)^m * B)^m * δ^U.card := by rw [mul_pow,pow_mul]; ring

end LevyProbe
