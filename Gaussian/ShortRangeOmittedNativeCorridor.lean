module

public import Gaussian.ShortRangeOmittedActualAssembly

/-! Actual finite quantiles and the far cells in LSY Lemma 3.8. -/

@[expose] public section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- Extend a finite classical grid to integer ranks by clipping at its endpoints. -/
def shortRangeIntegerClassicalGrid {n : ℕ} (hn : 0 < n) (γ : Fin n → ℝ) (j : ℤ) : ℝ :=
  γ ⟨min j.toNat (n-1),by omega⟩

theorem shortRangeIntegerClassicalGrid_apply {n : ℕ} (hn : 0 < n) (γ : Fin n → ℝ) (i : Fin n) :
    shortRangeIntegerClassicalGrid hn γ (i.val:ℤ) = γ i := by
  apply congrArg γ
  apply Fin.ext
  change min ((i.val:ℤ).toNat) (n-1) = i.val
  rw [Int.toNat_natCast,min_eq_left (by have := i.isLt; omega)]

theorem monotone_shortRangeIntegerClassicalGrid {n : ℕ} (hn : 0 < n) {γ : Fin n → ℝ}
    (hγ : Monotone γ) : Monotone (shortRangeIntegerClassicalGrid hn γ) := by
  intro i j hij
  apply hγ
  change min i.toNat (n-1) ≤ min j.toNat (n-1)
  exact min_le_min (by omega) le_rfl

/-- The two outer rigid particles separate all far empirical ranks from the
observed energy. The two matching classical endpoints give the same
separation for every omitted point of the reference law. -/
theorem shortRange_omitted_far_separation_of_outer_ranks {n : ℕ} (v γ : Fin n → ℝ)
    (hV : Monotone v) (a b : Fin n) {E G err : ℝ} (hG : 0 ≤ G) (hErr : err ≤ G)
    (ha : |v a-γ a| ≤ err) (hb : |v b-γ b| ≤ err)
    (hLeft : γ a+2*G ≤ E) (hRight : E ≤ γ b-2*G) :
    let Q := (Finset.univ : Finset (Fin n)).filter
      (fun j => (a.val:ℤ) < (j.val:ℤ) ∧ (j.val:ℤ) ≤ (b.val:ℤ))
    (∀ j ∈ Finset.univ \ Q, G ≤ |E-v j|) ∧
      ∀ x ∈ (Ioc (γ a) (γ b))ᶜ, G ≤ |E-x| := by
  intro Q
  refine ⟨?_,?_⟩
  · intro i hi
    have hNot : i ∉ Q := (Finset.mem_sdiff.mp hi).2
    have hEdge : i ≤ a ∨ b < i := by
      by_cases hia : i ≤ a
      · exact Or.inl hia
      · by_cases hib : b < i
        · exact Or.inr hib
        · apply False.elim (hNot _)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
          · exact_mod_cast (lt_of_not_ge hia : a < i)
          · exact_mod_cast (le_of_not_gt hib : i ≤ b)
    rcases hEdge with h | h
    · have hV' := hV h
      exact (by linarith only [hLeft,hErr,(abs_le.mp ha).2,hV'] : G ≤ E-v i).trans (le_abs_self _)
    · have hV' := hV h.le
      exact (by linarith only [hRight,hErr,(abs_le.mp hb).1,hV'] : G ≤ -(E-v i)).trans (neg_le_abs _)
  · intro x hx
    have h : ¬ (γ a < x ∧ x ≤ γ b) := hx
    rcases not_and_or.mp h with h | h
    · exact (by linarith only [hLeft,hG,le_of_not_gt h] : G ≤ E-x).trans (le_abs_self _)
    · exact (by linarith only [hRight,hG,(lt_of_not_ge h).le] : G ≤ -(E-x)).trans (neg_le_abs _)

end LevyProbe
