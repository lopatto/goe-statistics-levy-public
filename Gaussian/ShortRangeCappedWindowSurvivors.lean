module

public import Gaussian.ShortRangeCappedWindowOpen
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Prod

/-! Measurable and open sets of safe shortened labels on a compact time window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped unitInterval

namespace LevyProbe

/-- Surviving caps agree with a strictly safe cap of finer resolution. The survivor set is
open in the full input space, and every survivor solves the ordered uncapped equation. -/
theorem isOpen_shortRangeWindow_survivors {n : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Fin (n+1) → Finset (Fin (n+1))) {N : ℝ} (hN : 0 < N)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (hγM : StrictAnti γ)
    {X : (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T → DysonWindowPath (n+1) T}
    {F : ℕ → (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T → DysonWindowPath (n+1) T}
    (hCap : ∀ k p, AdditiveDriftWindowSolves hT.le (shortRangeCappedRepulsion J N (γ k))
      p.1 p.2 (F k p))
    (hSame : ∀ p {k l}, k ≤ l →
      EqOn (extendDysonWindowPath hT.le (F k p)) (extendDysonWindowPath hT.le (F l p))
        (Icc 0 (dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (F k p))))
    (hUncap : ∀ p k, dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (F k p) = T →
      X p = F k p ∧ AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N) p.1 p.2 (X p)) :
    let W := {p | ∃ k, dysonWindowFirstHit hT.le (dysonAdjacentGapBadSet n (γ k)) (F k p) = T}
    IsOpen W ∧ ∀ p ∈ W, AdditiveDriftWindowSolves hT.le (shortRangeMaskedDysonRepulsion J N)
      p.1 p.2 (X p) ∧ ∀ t, StrictMono (X p t) := by
  intro W
  have hv (k : ℕ) := exists_open_shortRangeCappedWindow_safe hT.le J hN (hγ k)
    (hCap k) (fun p => hUncap p k)
  choose V hV hSafe hX using hv
  have hInc (k : ℕ) {p : (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T} (hp : p ∈ V k) :
      p ∈ W := by
    have hA := isClosed_dysonAdjacentGapBadSet n (γ k)
    have hh := dysonWindowFirstHit_mem_Icc hT.le hA (F k p)
    refine ⟨k,le_antisymm hh.2 ?_⟩
    by_contra! hlt
    have hHit := dysonWindowFirstHit_state_mem_of_lt hT.le hA (F k p) hlt
    rw [extendDysonWindowPath_of_mem hT.le _ hh] at hHit
    exact (hSafe k p).1 hp _ hHit
  have hW : W = ⋃ k, V k := by
    ext p
    refine ⟨?_,fun hp => by obtain ⟨k,hk⟩ := mem_iUnion.1 hp; exact hInc k hk⟩
    rintro ⟨k,hk⟩
    have hAgree := hSame p (Nat.le_succ k)
    rw [hk] at hAgree
    have hFine := shortRangeCappedWindow_strict_safe_of_survival hT (hγM (Nat.lt_succ_self k)) hAgree hk
    exact mem_iUnion.2 ⟨k+1,(hSafe (k+1) p).2 hFine⟩
  rw [hW]
  refine ⟨isOpen_iUnion hV,?_⟩
  intro p hp
  obtain ⟨k,hk⟩ := mem_iUnion.1 hp
  exact (hX k p hk).2

/-- A jointly measurable survivor condition that holds almost surely at each fixed label
holds for almost every label on one probability-one event. -/
theorem ae_ae_unitLabel_of_forall_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {q : Ω → I → Prop}
    (hMeas : MeasurableSet {p : Ω × I | q p.1 p.2})
    (h : ∀ a : I, ∀ᵐ ω ∂P, q ω a) :
    ∀ᵐ ω ∂P, ∀ᵐ a : I, q ω a :=
  (ae_ae_comm hMeas).2 (Eventually.of_forall h)

end LevyProbe
