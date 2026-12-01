module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! A path missing a deleted site cancels in the alternating sum over masks. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

private theorem sum_powerset_sign_mul_eq_zero_of_missing {ι : Type*} [DecidableEq ι]
    (T V : Finset ι) (a : ι) (haT : a ∈ T) (haV : a ∉ V) (z : ℂ) :
    (∑ U ∈ T.powerset, if V ⊆ U then (-1 : ℂ)^U.card*z else 0) = 0 := by
  let T₀ := T.erase a
  have hT : insert a T₀ = T := Finset.insert_erase haT
  have h₀ : a ∉ T₀ := Finset.notMem_erase a T
  rw [← hT,Finset.sum_powerset_insert h₀,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro U hU
  have haU : a ∉ U := fun h => h₀ (Finset.mem_powerset.mp hU h)
  have hSub : V ⊆ insert a U ↔ V ⊆ U := by
    constructor
    · intro h x hx
      rcases Finset.mem_insert.mp (h hx) with he | hu
      · exact False.elim (haV (he ▸ hx))
      · exact hu
    · intro h x hx
      exact Finset.mem_insert_of_mem (h hx)
  simp only [hSub,Finset.card_insert_of_notMem haU,pow_succ]
  split <;> ring

/-- Every path with fewer vertices than sites in T cancels when the
sum over all allowed masks is signed by their cardinality. -/
theorem sum_powerset_sign_mul_sum_short_paths_eq_zero {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (k : ℕ) (hk : k < T.card)
    (weight : (Fin k → {a : ι // a ∈ T}) → ℂ) :
    (∑ U ∈ T.powerset, (-1 : ℂ)^U.card *
      ∑ p : Fin k → {a : ι // a ∈ T}, if ∀ j, (p j).val ∈ U then weight p else 0) = 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  let V := Finset.univ.image (fun j => (p j).val)
  have hVk : V.card ≤ k := by
    simpa [V] using (Finset.card_image_le (s := Finset.univ)
      (f := fun j : Fin k => (p j).val))
  have hMissing : ¬ T ⊆ V := fun h => (not_le_of_gt hk) ((Finset.card_le_card h).trans hVk)
  obtain ⟨a,haT,haV⟩ := Finset.not_subset.mp hMissing
  have hMask (U : Finset ι) : (∀ j, (p j).val ∈ U) ↔ V ⊆ U := by
    simp [V,Finset.image_subset_iff]
  simp_rw [hMask,mul_ite,mul_zero]
  exact sum_powerset_sign_mul_eq_zero_of_missing T V a haT haV (weight p)

end LevyProbe
