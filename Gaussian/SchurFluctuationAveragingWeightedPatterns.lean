module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Weighted finite site patterns in the Schur fluctuation moment expansion. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The multiplicity with which a site occurs among the labeled factors. -/
def siteMultiplicity {I J : Type*} [Fintype I] [DecidableEq J] (f : I → J) (j : J) : ℕ :=
  (Finset.univ.filter fun a => f a = j).card

/-- The number of sites represented by only one factor. -/
def singletonSiteCount {I J : Type*} [Fintype I] [DecidableEq J] (f : I → J) : ℕ :=
  ((Finset.univ.image f).filter fun j => siteMultiplicity f j = 1).card

private def siteRepresentative {I J : Type*} [Fintype I] [DecidableEq J]
    (f : I → J) (j : ↥(Finset.univ.image f)) : I :=
  Classical.choose (Finset.mem_image.mp j.property)

private def sitePattern {I J : Type*} [Fintype I] [DecidableEq J] (f : I → J) (a : I) : I :=
  siteRepresentative f ⟨f a,Finset.mem_image_of_mem f (Finset.mem_univ a)⟩

private theorem sitePattern_spec {I J : Type*} [Fintype I] [DecidableEq J] (f : I → J) (a : I) :
    f (sitePattern f a) = f a :=
  (Classical.choose_spec (Finset.mem_image.mp
    (Finset.mem_image_of_mem f (Finset.mem_univ a)))).2

private theorem sitePattern_eq_iff {I J : Type*} [Fintype I] [DecidableEq J]
    (f : I → J) (a b : I) : sitePattern f a = sitePattern f b ↔ f a = f b := by
  constructor
  · intro h
    simpa only [sitePattern_spec] using congrArg f h
  · intro h
    exact congrArg (siteRepresentative f) (Subtype.ext h)

private theorem siteMultiplicity_pos {I J : Type*} [Fintype I] [DecidableEq J]
    (f : I → J) {j : J} (hj : j ∈ Finset.univ.image f) : 0 < siteMultiplicity f j := by
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hj
  exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩

/-- Every site word is determined by a partition of its labels and the site
assigned to each block. Allowing every partition labeling and arbitrary block
assignments bounds the weighted sum by one product of per-block moments for
each of at most `m^m` partitions. -/
theorem sum_weightedSiteWords_le_of_multiplicity_bounds
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (w : J → ℝ) (hW : ∀ j, 0 ≤ w j) (c : ℕ → ℝ) (hC : ∀ k, 0 ≤ c k)
    {B : ℝ}
    (hMom : ∀ k : ℕ, 0 < k → c k * (∑ j, w j ^ k) ≤ B ^ k) :
    (∑ f : I → J, ∏ j ∈ Finset.univ.image f, c (siteMultiplicity f j) * w j ^ siteMultiplicity f j) ≤
      (Fintype.card I : ℝ) ^ Fintype.card I * B ^ Fintype.card I := by
  classical
  let Assignment (p : I → I) := ↥(Finset.univ.image p) → J
  let Word := Sigma Assignment
  let encode (f : I → J) : Word := ⟨sitePattern f,fun a => f a.val⟩
  have hInj : Function.Injective encode := by
    intro f g h
    let read (a : I) (v : Word) : J :=
      v.2 ⟨v.1 a,Finset.mem_image_of_mem v.1 (Finset.mem_univ a)⟩
    funext a
    have he := congrArg (read a) h
    change f (sitePattern f a) = g (sitePattern g a) at he
    simpa only [sitePattern_spec] using he
  let weight (v : Word) : ℝ :=
    ∏ a : ↥(Finset.univ.image v.1),
      c (siteMultiplicity v.1 a.val) * (w (v.2 a)) ^ siteMultiplicity v.1 a.val
  have hWeightNonneg (v : Word) : 0 ≤ weight v :=
    Finset.prod_nonneg fun a _ => mul_nonneg (hC _) (pow_nonneg (hW _) _)
  have hWeight (f : I → J) :
      weight (encode f) =
        ∏ j ∈ Finset.univ.image f, c (siteMultiplicity f j) * w j ^ siteMultiplicity f j := by
    let p := sitePattern f
    let t := Finset.univ.image p
    have hImage : t.image f = Finset.univ.image f := by
      rw [show t = Finset.univ.image p from rfl,Finset.image_image]
      have hp : f ∘ p = f := funext fun a => sitePattern_spec f a
      exact congrArg (fun g : I → J => Finset.univ.image g) hp
    have hInjOn : Set.InjOn f (↑t : Set I) := by
      intro a ha b hb h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      exact (sitePattern_eq_iff f i j).mpr (by simpa only [p,sitePattern_spec] using h)
    have hMultiplicity (a : I) (ha : a ∈ t) :
        siteMultiplicity p a = siteMultiplicity f (f a) := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      simp only [p,siteMultiplicity,sitePattern_spec,sitePattern_eq_iff]
    change (∏ a : t, c (siteMultiplicity p a.val) * w (f a.val) ^ siteMultiplicity p a.val) = _
    rw [← hImage,Finset.prod_image hInjOn]
    trans ∏ a : t, c (siteMultiplicity f (f a.val)) * w (f a.val) ^ siteMultiplicity f (f a.val)
    · exact Finset.prod_congr rfl fun a _ => by rw [hMultiplicity a.val a.property]
    · rw [Finset.univ_eq_attach]
      exact Finset.prod_attach t (fun a => c (siteMultiplicity f (f a)) *
        w (f a) ^ siteMultiplicity f (f a))
  have hPartition (p : I → I) :
      (∑ q : Assignment p, weight ⟨p,q⟩) ≤ B ^ Fintype.card I := by
    change (∑ q : Assignment p, ∏ j : ↥(Finset.univ.image p),
      c (siteMultiplicity p j.val) * w (q j) ^ siteMultiplicity p j.val) ≤ _
    rw [← Fintype.prod_sum (fun (j : ↥(Finset.univ.image p)) (i : J) =>
      c (siteMultiplicity p j.val) * w i ^ siteMultiplicity p j.val)]
    simp_rw [← Finset.mul_sum]
    have hSizes : (∑ j : ↥(Finset.univ.image p), siteMultiplicity p j.val) = Fintype.card I := by
      rw [Finset.univ_eq_attach,Finset.sum_attach]
      exact (Finset.card_eq_sum_card_image p Finset.univ).symm
    rw [← hSizes,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀
    · intro j _
      exact mul_nonneg (hC _) (Finset.sum_nonneg fun i _ => pow_nonneg (hW i) _)
    · intro j _
      exact hMom _ (siteMultiplicity_pos p j.property)
  calc
    _ = ∑ f : I → J, weight (encode f) := by simp_rw [hWeight]
    _ = ∑ v ∈ Finset.univ.image encode, weight v := (Finset.sum_image hInj.injOn).symm
    _ ≤ ∑ v : Word, weight v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun v _ _ => hWeightNonneg v
    _ = ∑ p : I → I, ∑ q : Assignment p, weight ⟨p,q⟩ := Fintype.sum_sigma _
    _ ≤ ∑ _ : I → I, B ^ Fintype.card I := Finset.sum_le_sum fun p _ => hPartition p
    _ = _ := by simp [nsmul_eq_mul]

/-- A factor of `δ` for every singleton site suffices for the sharp weighted
moment scale when the weights have bounded total mass, squared mass of order
`δ²`, and individual size at most `δ`. -/
theorem sum_singletonWeightedSiteWords_le
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (w : J → ℝ) (hW : ∀ j, 0 ≤ w j) {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hW₁ : (∑ j, w j) ≤ A) (hW₂ : (∑ j, w j ^ 2) ≤ A * δ ^ 2)
    (hMax : ∀ j, w j ≤ δ) :
    (∑ f : I → J, δ ^ singletonSiteCount f * ∏ a, w (f a)) ≤
      (Fintype.card I : ℝ) ^ Fintype.card I * (A * δ) ^ Fintype.card I := by
  let c (k : ℕ) : ℝ := if k = 1 then δ else 1
  have hc (k : ℕ) : 0 ≤ c k := by unfold c; split_ifs <;> positivity
  have hMom (k : ℕ) (hk : 0 < k) : c k * (∑ j, w j ^ k) ≤ (A * δ) ^ k := by
    by_cases hk₁ : k = 1
    · subst k
      simpa [c, mul_comm δ A] using mul_le_mul_of_nonneg_left hW₁ hδ
    have hk₂ : 2 ≤ k := by omega
    have hSplit : k = k - 2 + 2 := (Nat.sub_add_cancel hk₂).symm
    rw [show c k = 1 by simp [c,hk₁],one_mul]
    calc
      _ = ∑ j, w j ^ (k - 2) * w j ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [← pow_add,← hSplit]
      _ ≤ ∑ j, δ ^ (k - 2) * w j ^ 2 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hW j) (hMax j) _) (sq_nonneg _)
      _ ≤ δ ^ (k - 2) * (A * δ ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hW₂ (pow_nonneg hδ _)
      _ = A * δ ^ k := by rw [mul_left_comm,← pow_add,← hSplit]
      _ ≤ (A * δ) ^ k := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hδ _)
        simpa only [pow_one] using pow_le_pow_right₀ hA (show 1 ≤ k by omega)
  refine le_trans ?_ (sum_weightedSiteWords_le_of_multiplicity_bounds w hW c hc hMom)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib]
  congr 1
  · change δ ^ ((Finset.univ.image f).filter fun j => siteMultiplicity f j = 1).card =
      ∏ j ∈ Finset.univ.image f, if siteMultiplicity f j = 1 then δ else 1
    rw [← Finset.prod_filter,Finset.prod_const]
  · simpa only [siteMultiplicity,Finset.prod_const] using
      (Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ.image f)
        (g := f) (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a)) w).symm

end LevyProbe
