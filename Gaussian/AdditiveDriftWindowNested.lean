module

public import Gaussian.AdditiveDriftWindowCompatibility
public import Gaussian.DysonWindowStoppedPath
import Mathlib.Topology.Order.DenselyOrdered

/-! Consistency of successively relaxed drift caps on their safe time prefixes. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- Two globally defined capped paths agree up to the coarse cap's first exit.
If the finer cap's bad set is smaller, its first exit cannot be earlier. -/
theorem AdditiveDriftWindowSolves.firstHit_compatibility {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {R R' : (Fin n → ℝ) → Fin n → ℝ} {K : ℝ≥0} (hR' : LipschitzWith K R')
    {A A' : Set (Fin n → ℝ)} (hA : IsClosed A) (hA' : IsClosed A') (hSub : A' ⊆ A)
    (hDrift : ∀ x ∉ A, R x = R' x)
    {z : Fin n → ℝ} {C X Y : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT R z C X) (hY : AdditiveDriftWindowSolves hT R' z C Y) :
    dysonWindowFirstHit hT A X ≤ dysonWindowFirstHit hT A' Y ∧
      EqOn (extendDysonWindowPath hT X) (extendDysonWindowPath hT Y)
        (Icc 0 (dysonWindowFirstHit hT A X)) := by
  let a := dysonWindowFirstHit hT A X
  let b := dysonWindowFirstHit hT A' Y
  let x := extendDysonWindowPath hT X
  let y := extendDysonWindowPath hT Y
  have ha : a ∈ Icc 0 T := dysonWindowFirstHit_mem_Icc hT hA X
  have hb : b ∈ Icc 0 T := dysonWindowFirstHit_mem_Icc hT hA' Y
  have hOpen : EqOn x y (Ico 0 a) := by
    intro t ht
    have htT : t ≤ T := ht.2.le.trans ha.2
    have hAgree (v : Icc (0:ℝ) t) :
        R (X ⟨v.val,v.property.1,v.property.2.trans htT⟩) =
          R' (X ⟨v.val,v.property.1,v.property.2.trans htT⟩) := by
      apply hDrift
      have h := dysonWindowFirstHit_state_not_mem_before hT hA X v.property.1 (v.property.2.trans_lt ht.2)
      have hv : v.val ∈ Icc 0 T := ⟨v.property.1,v.property.2.trans htT⟩
      rw [extendDysonWindowPath_of_mem hT X hv] at h
      exact h
    have h := hX.restrict_eq_of_drift_agrees ht.1 htT hR' hY rfl hAgree
    let u : Icc (0:ℝ) t := ⟨t,ht.1,le_rfl⟩
    have hx : t ∈ Icc 0 T := ⟨ht.1,htT⟩
    change extendDysonWindowPath hT X t = extendDysonWindowPath hT Y t
    rw [extendDysonWindowPath_of_mem hT X hx,extendDysonWindowPath_of_mem hT Y hx]
    exact congrArg (fun f : DysonWindowPath n t => f u) h
  have hEq : EqOn x y (Icc 0 a) := by
    rcases eq_or_lt_of_le ha.1 with e | h
    · intro t ht
      have ht₀ : t = 0 := le_antisymm (ht.2.trans_eq e.symm) ht.1
      subst t
      have htT := left_mem_Icc.2 hT
      change extendDysonWindowPath hT X 0 = extendDysonWindowPath hT Y 0
      rw [extendDysonWindowPath_of_mem hT X htT,extendDysonWindowPath_of_mem hT Y htT,hX.initial,hY.initial]
    · let Q : Set ℝ := {t | x t = y t}
      have hClosed : IsClosed Q := isClosed_eq (continuous_extendDysonWindowPath hT X)
        (continuous_extendDysonWindowPath hT Y)
      have hClosure := closure_minimal (show Ico 0 a ⊆ Q from hOpen) hClosed
      rwa [closure_Ico h.ne] at hClosure
  refine ⟨?_,hEq⟩
  by_contra! h
  have hYhit := dysonWindowFirstHit_state_mem_of_lt hT hA' Y (h.trans_le ha.2)
  have hXhit : x b ∈ A := by
    rw [hEq ⟨hb.1,h.le⟩]
    exact hSub hYhit
  exact dysonWindowFirstHit_state_not_mem_before hT hA X hb.1 h hXhit

/-- A single family of measurable capped solution maps has nondecreasing safe durations,
and the solutions agree on the entire earlier safe window. -/
theorem exists_nested_additiveDriftWindowSolutions {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (R : ℕ → (Fin n → ℝ) → Fin n → ℝ) (A : ℕ → Set (Fin n → ℝ))
    (hR : ∀ k, ∃ K L : ℝ≥0, LipschitzWith K (R k) ∧ ∀ x, ‖R k x‖ ≤ L)
    (hA : ∀ k, IsClosed (A k)) (hSub : Antitone A)
    (hDrift : ∀ {k l}, k ≤ l → ∀ x ∉ A k, R k x = R l x) :
    ∃ F : ℕ → (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T,
      (∀ k, Measurable (F k)) ∧
      (∀ k p, AdditiveDriftWindowSolves hT (R k) p.1 p.2 (F k p)) ∧
      ∀ p, Monotone (fun k => dysonWindowFirstHit hT (A k) (F k p)) ∧
        ∀ {k l}, k ≤ l →
          EqOn (extendDysonWindowPath hT (F k p)) (extendDysonWindowPath hT (F l p))
            (Icc 0 (dysonWindowFirstHit hT (A k) (F k p))) := by
  choose K L hLip hNorm using hR
  choose F hF hSol using fun k => exists_lipschitz_additiveDriftWindowSolutionMap hT (hLip k) (hNorm k)
  have h (p : (Fin n → ℝ) × DysonWindowPath n T) {k l : ℕ} (hkl : k ≤ l) :=
    (hSol k p).firstHit_compatibility hT (hLip l) (hA k) (hA l) (hSub hkl) (hDrift hkl) (hSol l p)
  refine ⟨F,fun k => (hF k).continuous.measurable,hSol,fun p => ⟨?_,?_⟩⟩
  · intro k l hkl
    exact (h p hkl).1
  · intro k l hkl
    exact (h p hkl).2

end LevyProbe
