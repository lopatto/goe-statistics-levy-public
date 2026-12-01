module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-! Index geometry for passing directed finite speed to peak and Duhamel estimates. -/

@[expose] public section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- All ranks between two centered bulk endpoints remain in the bulk. -/
theorem shortRange_dist_center_le_of_mem_uIcc {n center radius : ℕ} {i l r : Fin n}
    (hi : i ∈ uIcc l r) (hl : Nat.dist l.val center ≤ radius)
    (hr : Nat.dist r.val center ≤ radius) : Nat.dist i.val center ≤ radius := by
  rcases le_total l r with hlr | hrl
  · have h : i ∈ Icc l r := by simpa only [uIcc_of_le hlr] using hi
    have hli : l ≤ i := h.1
    have hir : i ≤ r := h.2
    change l.val ≤ i.val at hli
    change i.val ≤ r.val at hir
    unfold Nat.dist at *
    omega
  · have h : i ∈ Icc r l := by simpa only [uIcc_of_ge hrl] using hi
    have hri : r ≤ i := h.1
    have hil : i ≤ l := h.2
    change r.val ≤ i.val at hri
    change i.val ≤ l.val at hil
    unfold Nat.dist at *
    omega

/-- Either direction of a distant pair with one endpoint in the
inner bulk is eligible for the original two-time finite-speed event. -/
theorem shortRange_centered_tail_case_of_one_inner {n center core speed : ℕ} {i j : Fin n}
    (hDist : 2*speed < Nat.dist j.val i.val)
    (hInner : Nat.dist i.val center ≤ core ∨ Nat.dist j.val center ≤ core) :
    (Nat.dist j.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
      (Nat.dist i.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
      (core < Nat.dist j.val center ∧ core < Nat.dist i.val center ∧
        ((j.val ≤ center ∧ center ≤ i.val) ∨ (i.val ≤ center ∧ center ≤ j.val))) := by
  rcases hInner with hi | hj
  · exact Or.inr (Or.inl ⟨hi,hDist⟩)
  · exact Or.inl ⟨hj,hDist⟩

/-- A pair straddling two cuts in the inner bulk has an inner
endpoint or crosses the center with both endpoints outside. -/
theorem shortRange_centered_tail_case_of_straddling {n center core speed : ℕ}
    {i j l r : Fin n}
    (hLeft : Nat.dist l.val center ≤ core) (hRight : Nat.dist r.val center ≤ core) (hlr : l ≤ r)
    (hDist : 2*speed < Nat.dist l.val r.val)
    (hSide : (i ≤ l ∧ r ≤ j) ∨ (r ≤ i ∧ j ≤ l)) :
    (Nat.dist j.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
      (Nat.dist i.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
      (core < Nat.dist j.val center ∧ core < Nat.dist i.val center ∧
        ((j.val ≤ center ∧ center ≤ i.val) ∨ (i.val ≤ center ∧ center ≤ j.val))) := by
  change l.val ≤ r.val at hlr
  have hSide' : (i.val ≤ l.val ∧ r.val ≤ j.val) ∨ (r.val ≤ i.val ∧ j.val ≤ l.val) := hSide
  have hFar : 2*speed < Nat.dist j.val i.val := by
    unfold Nat.dist at hDist ⊢
    omega
  by_cases hi : Nat.dist i.val center ≤ core
  · exact shortRange_centered_tail_case_of_one_inner hFar (Or.inl hi)
  · by_cases hj : Nat.dist j.val center ≤ core
    · exact shortRange_centered_tail_case_of_one_inner hFar (Or.inr hj)
    · refine Or.inr (Or.inr ⟨lt_of_not_ge hj,lt_of_not_ge hi,?_⟩)
      have hLeft' : center ≤ l.val + core := by unfold Nat.dist at hLeft; omega
      have hRight' : r.val ≤ center + core := by unfold Nat.dist at hRight; omega
      unfold Nat.dist at hi hj
      omega

/-- A centered bulk ball and the complement of a wider ball are
uniformly separated in both label directions. -/
theorem shortRange_centered_dist_lt_of_le_of_lt {n center core outer gap : ℕ} {i j : Fin n}
    (hGap : core + gap ≤ outer) (hi : Nat.dist i.val center ≤ core)
    (hj : outer < Nat.dist j.val center) : gap < Nat.dist i.val j.val := by
  have h := Nat.dist.triangle_inequality j.val i.val center
  rw [Nat.dist_comm j.val i.val] at h
  omega

end LevyProbe
