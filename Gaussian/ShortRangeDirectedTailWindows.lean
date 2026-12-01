module

public import Gaussian.ShortRangeParticleKernelMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Directed finite-speed tails on the full two-time triangle and its subwindows. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped Matrix

namespace LevyProbe

/-- The three rank alternatives in the original two-time finite-speed
estimate, with the maximum elapsed time in counting units. -/
def ShortRangeDirectedTailOn {n : ℕ} (a b : ℝ) (cutoff center core speed : ℕ)
    (leakage : ℝ) (U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ s t : ℝ, (s,t) ∈ shortRangeTimeTriangle a b → (n:ℝ)*(t-s) ≤ (cutoff:ℝ) →
    ∀ i j : Fin n,
      ((Nat.dist j.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
        (Nat.dist i.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
        (core < Nat.dist j.val center ∧ core < Nat.dist i.val center ∧
          ((j.val ≤ center ∧ center ≤ i.val) ∨ (i.val ≤ center ∧ center ≤ j.val)))) →
        U s t i j ≤ leakage

/-- View the original selected-entry event as a directed tail for the
underlying finite matrix evolution. -/
theorem shortRange_directedTailOn_of_measurable_entries {n : ℕ} {a b : ℝ}
    (hn : 0 < n) (x : ShortRangeParticlePath n a b) (left right cutoff center core speed : ℕ)
    {scale leakage : ℝ} (hScale : 0 ≤ scale)
    (hEvent : ∀ s t : ℝ, (s,t) ∈ shortRangeTimeTriangle a b → t-s ≤ (cutoff:ℝ)/(n:ℝ) →
      ∀ i j : Fin n,
        ((Nat.dist j.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
          (Nat.dist i.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
          (core < Nat.dist j.val center ∧ core < Nat.dist i.val center ∧
            ((j.val ≤ center ∧ center ≤ i.val) ∨ (i.val ≤ center ∧ center ≤ j.val)))) →
        shortRangeMeasurableParticleKernel left right cutoff scale i j (x,(s,t)) ≤ leakage) :
    ShortRangeDirectedTailOn a b cutoff center core speed leakage
      (shortRangeRatePathKernel (shortRangeParticleRatePath left right cutoff scale x)) := by
  intro s t hst hTime i j hRank
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hTime' : t-s ≤ (cutoff:ℝ)/(n:ℝ) := (le_div_iff₀ hnR).mpr (by rw [mul_comm]; exact hTime)
  rw [← shortRangeMeasurableParticleKernel_apply left right cutoff hScale x hst i j]
  exact hEvent s t hst hTime' i j hRank

/-- A subwindow contained in the mask clock automatically satisfies
the elapsed-time condition in its finite-speed event. -/
theorem ShortRangeDirectedTailOn.entry_le_of_subwindow {n : ℕ} {a b s t : ℝ}
    {cutoff center core speed : ℕ} {leakage : ℝ} {U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hTail : ShortRangeDirectedTailOn a b cutoff center core speed leakage U)
    (hst : (s,t) ∈ shortRangeTimeTriangle a b) (hTime : (n:ℝ)*(t-s) ≤ (cutoff:ℝ)) :
    ∀ p ∈ shortRangeTimeTriangle s t, ∀ i j : Fin n,
      ((Nat.dist j.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
        (Nat.dist i.val center ≤ core ∧ 2*speed < Nat.dist j.val i.val) ∨
        (core < Nat.dist j.val center ∧ core < Nat.dist i.val center ∧
          ((j.val ≤ center ∧ center ≤ i.val) ∨ (i.val ≤ center ∧ center ≤ j.val)))) → U p.1 p.2 i j ≤ leakage := by
  intro p hp i j hRank
  exact hTail p.1 p.2 ⟨hst.1.trans hp.1,hp.2.1,hp.2.2.trans hst.2.2⟩
    ((mul_le_mul_of_nonneg_left (by linarith only [hp.1,hp.2.2]) (Nat.cast_nonneg n)).trans hTime)
    i j hRank

end LevyProbe
