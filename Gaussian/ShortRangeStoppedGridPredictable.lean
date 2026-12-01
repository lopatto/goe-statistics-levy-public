module

public import Gaussian.MatrixBrownianNoncollisionStop
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The active coefficients in a sampled stopped energy depend only on the left history. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- At a deterministic grid point, the safe-prefix weight preserves measurability in the
past filtration and square integrability in the full probability space. -/
theorem measurable_memLp_dysonGridActive_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {t : ℕ → ℝ≥0} (ht : Monotone t)
    (G : ℕ → Set Ω) (hG : ∀ k, MeasurableSet[ℱ (t k)] (G k))
    (j : ℕ) (H : Ω → ℝ) (hH : Measurable[ℱ (t j)] H) (hHp : MemLp H 2 P) :
    let F (ω : Ω) := dysonGridActive (fun k => ω ∈ G k) j * H ω
    Measurable[ℱ (t j)] F ∧ MemLp F 2 P := by
  classical
  intro F
  let A : Set Ω := ⋂ k : Fin (j+1), G k.val
  have hA : MeasurableSet[ℱ (t j)] A := MeasurableSet.iInter fun k =>
    ℱ.mono (ht (Nat.le_of_lt_succ k.isLt)) _ (hG k.val)
  have hEq : F = A.indicator H := by
    funext ω
    have hMem : ω ∈ A ↔ ∀ k ≤ j, ω ∈ G k := by
      change (ω ∈ ⋂ k : Fin (j+1), G k.val) ↔ _
      rw [mem_iInter]
      exact ⟨fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩,
        fun h k => h k.val (Nat.le_of_lt_succ k.isLt)⟩
    change dysonGridActive (fun k => ω ∈ G k) j * H ω = A.indicator H ω
    by_cases ha : ω ∈ A
    · rw [dysonGridActive, ite_eq_left (hMem.mp ha), one_mul, indicator_of_mem ha]
    · rw [dysonGridActive, ite_eq_right (mt hMem.mpr ha), zero_mul, indicator_of_notMem ha]
  rw [hEq]
  exact ⟨hH.indicator hA, hHp.indicator (ℱ.le (t j) A hA).nullMeasurableSet⟩

end LevyProbe
