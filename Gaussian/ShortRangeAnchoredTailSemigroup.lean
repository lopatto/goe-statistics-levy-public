module

public import Gaussian.ShortRangeFiniteSpeedKernel
public import Mathlib.Data.Nat.Dist

/-! The deterministic two-time transfer from a common finite-speed anchor. -/

@[expose] public section

noncomputable section

open Set
open scoped Matrix

namespace LevyProbe

/-- LSY (4.34)–(4.39). An anchored column bound for inner source labels and
inward or across-center exterior sources controls the two-time entry in the
corresponding windows. The row choice costs exactly one factor of the size. -/
theorem ShortRangeKernelOn.entry_le_of_centered_anchor_tails {n : ℕ}
    {rate : ℝ → Fin n → Fin n → ℝ} {l T : ℝ} {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn rate l T U)
    (hSym : ∀ t ∈ Icc l T, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ Icc l T, ∀ i j, 0 ≤ rate t i j)
    {q s t : ℝ} (hq : q ∈ Icc l T) (hs : s ∈ Icc q T) (ht : t ∈ Icc s T)
    (a b : Fin n) (center core bridge middle outer speed : ℕ)
    (hCore : core+speed ≤ bridge) (hBridge : bridge+speed ≤ middle) (hOuter : middle+speed ≤ outer)
    {p : ℝ} (hp : p < (n:ℝ)⁻¹) :
    let d (i : Fin n) := Nat.dist i.val center
    let opposite (i j : Fin n) :=
      (i.val ≤ center ∧ center ≤ j.val) ∨ (j.val ≤ center ∧ center ≤ i.val)
    (∀ u ∈ Icc q T, ∀ i j,
      (d j ≤ outer ∧ speed < Nat.dist j.val i.val) ∨
        (outer < d j ∧ (d i ≤ middle ∨ opposite j i)) → U q u i j ≤ p) →
    ((d a ≤ middle ∧ 2*speed < Nat.dist a.val b.val) ∨
      (middle < d a ∧ (d b ≤ core ∨ opposite a b))) →
    U s t b a ≤ (n:ℝ)*p := by
  intro d opposite hAnchor hCase
  have hqt : t ∈ Icc q T := ⟨hs.1.trans ht.1,ht.2⟩
  have hTriangle (i j : Fin n) : d i ≤ Nat.dist i.val j.val+d j :=
    Nat.dist.triangle_inequality _ _ _
  have hOppDist (i j : Fin n) (h : opposite i j) : d i ≤ Nat.dist i.val j.val := by
    dsimp only [opposite,d] at h ⊢
    rcases h with ⟨hi,hj⟩ | ⟨hj,hi⟩ <;> unfold Nat.dist <;> omega
  have hOppSym (i j : Fin n) (h : opposite i j) : opposite j i := h.symm
  have hCard : p < (Fintype.card (Fin n):ℝ)⁻¹ := by simpa only [Fintype.card_fin] using hp
  have hApply (S : Set (Fin n)) (hEx : ∀ j ∉ S, U q s a j ≤ p)
      (hIn : ∀ j ∈ S, U q t b j ≤ p) : U s t b a ≤ (n:ℝ)*p := by
    simpa only [Fintype.card_fin] using hU.entry_le_of_anchor_tails hSym hRate hq hs ht a b S hCard hEx hIn
  rcases hCase with ⟨ha,hab⟩ | ⟨ha,hb⟩
  · let S : Set (Fin n) := {j | Nat.dist j.val a.val ≤ speed}
    apply hApply S
    · intro j hj
      by_cases hj' : d j ≤ outer
      · exact hAnchor s hs a j (Or.inl ⟨hj',lt_of_not_ge hj⟩)
      · exact hAnchor s hs a j (Or.inr ⟨lt_of_not_ge hj',Or.inl ha⟩)
    · intro j hj
      have hd : Nat.dist j.val a.val ≤ speed := hj
      have hdj : d j ≤ outer := by have h := hTriangle j a; omega
      have hFar : speed < Nat.dist j.val b.val := by
        have h := Nat.dist.triangle_inequality a.val j.val b.val
        rw [Nat.dist_comm a.val j.val] at h
        omega
      exact hAnchor t hqt b j (Or.inl ⟨hdj,hFar⟩)
  · let same (i j : Fin n) :=
      (i.val ≤ center ∧ j.val ≤ center) ∨ (center ≤ i.val ∧ center ≤ j.val)
    let S : Set (Fin n) := {j | same a j ∧ bridge < d j}
    have haNe : a.val ≠ center := by
      intro he
      simp only [d,he,Nat.dist_self,not_lt_zero] at ha
    have hOppOfNotSame (j : Fin n) (hj : ¬same a j) : opposite a j := by
      dsimp only [same, opposite] at *
      omega
    have hOppOfSame (j : Fin n) (hj : same a j) (hab : opposite a b) : opposite j b := by
      dsimp only [same, opposite] at *
      omega
    apply hApply S
    · intro j hj
      have hj' : d j ≤ bridge ∨ opposite a j := by
        by_cases hd : d j ≤ bridge
        · exact Or.inl hd
        · exact Or.inr (hOppOfNotSame j fun he => hj ⟨he,lt_of_not_ge hd⟩)
      by_cases hs' : d j ≤ outer
      · have hgap : speed < Nat.dist j.val a.val := by
          rcases hj' with hsmall | hopp
          · have h := hTriangle a j
            rw [Nat.dist_comm a.val j.val] at h
            omega
          · have h := hOppDist a j hopp
            rw [Nat.dist_comm a.val j.val] at h
            omega
        exact hAnchor s hs a j (Or.inl ⟨hs',hgap⟩)
      · have hop : opposite j a := hOppSym a j (hj'.resolve_left (by omega))
        exact hAnchor s hs a j (Or.inr ⟨lt_of_not_ge hs',Or.inr hop⟩)
    · intro j hj
      obtain ⟨hSame,hDj⟩ : same a j ∧ bridge < d j := hj
      by_cases hs' : d j ≤ outer
      · have hgap : speed < Nat.dist j.val b.val := by
          rcases hb with hsmall | hopp
          · have h := hTriangle j b
            omega
          · have h := hOppDist j b (hOppOfSame j hSame hopp)
            omega
        exact hAnchor t hqt b j (Or.inl ⟨hs',hgap⟩)
      · have hb' : d b ≤ middle ∨ opposite j b := hb.imp (by omega) (hOppOfSame j hSame)
        exact hAnchor t hqt b j (Or.inr ⟨lt_of_not_ge hs',hb'⟩)

end LevyProbe
