module

public import Gaussian.MatrixBrownianNoncollisionStop
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! The sampled stopped weighted process retains exactly the predictable increments. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- At a grid step before the last date, a first-exit stopped process moves precisely
when all checks through the left endpoint have passed. -/
theorem dysonGridStopped_sub_succ (Good : ℕ → Prop) (m : ℕ) (F : ℕ → ℝ) {j : ℕ} (hj : j < m) :
    let τ := dysonGridStopIndex Good m
    F (min (j+1) τ) - F (min j τ) = dysonGridActive Good j * (F (j+1) - F j) := by
  classical
  intro τ
  by_cases h : ∀ k ≤ j, Good k
  · have hτ : j < τ := (lt_dysonGridStopIndex_iff Good m j).mpr ⟨hj,h⟩
    rw [min_eq_left hτ.le, min_eq_left (Nat.succ_le_of_lt hτ), dysonGridActive, ite_eq_left h, one_mul]
  · have hτ : τ ≤ j := le_of_not_gt fun hlt => h ((lt_dysonGridStopIndex_iff Good m j).mp hlt).2
    rw [min_eq_right hτ, min_eq_right (hτ.trans (Nat.le_succ j)), sub_self,
      dysonGridActive, ite_eq_right h, zero_mul]

/-- Measurability of the capped first-exit index for varying measurable checks. -/
theorem measurable_dysonGridStopIndex_of_events {Ω : Type*} [MeasurableSpace Ω]
    (G : ℕ → Set Ω) (hG : ∀ k, MeasurableSet (G k)) (m : ℕ) :
    Measurable (fun ω => dysonGridStopIndex (fun k => ω ∈ G k) m) := by
  classical
  unfold dysonGridStopIndex
  apply measurable_findGreatest
  intro r _
  have hEq : {ω | ∀ j < r, ω ∈ G j} = ⋂ j : Fin r, G j.val := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j,hj⟩⟩
  rw [hEq]
  exact MeasurableSet.iInter fun j => hG j.val

/-- A sampled process evaluated at the capped first exit, stopped at an earlier
fixed grid index if requested, is measurable. -/
theorem measurable_dysonGridStoppedValue {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (G : ℕ → Set Ω) (hG : ∀ k, MeasurableSet (G k)) (m j : ℕ)
    (F : ℕ → Ω → E) (hF : ∀ k, Measurable (F k)) :
    Measurable (fun ω => F (min j (dysonGridStopIndex (fun k => ω ∈ G k) m)) ω) := by
  let τ (ω : Ω) := dysonGridStopIndex (fun k => ω ∈ G k) m
  have hτ : Measurable τ := measurable_dysonGridStopIndex_of_events G hG m
  intro S hS
  have hIndex : Measurable (fun ω => min j (τ ω)) := (measurable_of_countable (min j)).comp hτ
  have hEq : (fun ω => F (min j (τ ω)) ω) ⁻¹' S =
      ⋃ k : ℕ, ((fun ω => min j (τ ω)) ⁻¹' {k}) ∩ (F k) ⁻¹' S := by
    ext ω
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨min j (τ ω), rfl, h⟩
    · intro h
      obtain ⟨k, hk, hFS⟩ := mem_iUnion.mp h
      change min j (τ ω) = k at hk
      change F (min j (τ ω)) ω ∈ S
      rwa [hk]
  rw [hEq]
  exact MeasurableSet.iUnion fun k => (hIndex (measurableSet_singleton k)).inter ((hF k) hS)

/-- `universalityperturbation2`: the one-step stopped energy inequality has the same
predictable centered term as the unstopped process and can use the full nonnegative
error budget. The drift bound is needed only on the active event for that step. -/
theorem shortRange_stoppedGrid_step_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : ℕ → Set Ω) (m : ℕ) (F : ℕ → Ω → ℝ) (X R : Ω → ℝ)
    {j : ℕ} (hj : j < m) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ k ω, 0 ≤ F k ω) (hR : 0 ≤ᵐ[P] R)
    (hStep : ∀ᵐ ω ∂P, (∀ k ≤ j, ω ∈ G k) →
      F (j+1) ω ≤ (1+c)*F j ω + X ω + R ω) :
    let τ (ω : Ω) := dysonGridStopIndex (fun k => ω ∈ G k) m
    ∀ᵐ ω ∂P, F (min (j+1) (τ ω)) ω ≤ (1+c)*F (min j (τ ω)) ω +
      dysonGridActive (fun k => ω ∈ G k) j * X ω + R ω := by
  intro τ
  filter_upwards [hR,hStep] with ω hr hs
  classical
  by_cases h : ∀ k ≤ j, ω ∈ G k
  · have hτ : j < τ ω := (lt_dysonGridStopIndex_iff _ m j).mpr ⟨hj,h⟩
    rw [min_eq_left (Nat.succ_le_of_lt hτ), min_eq_left hτ.le, dysonGridActive, ite_eq_left h, one_mul]
    exact hs h
  · have hτ : τ ω ≤ j := le_of_not_gt fun hl => h ((lt_dysonGridStopIndex_iff _ m j).mp hl).2
    rw [min_eq_right (hτ.trans (Nat.le_succ j)), min_eq_right hτ,
      dysonGridActive, ite_eq_right h, zero_mul, add_zero]
    have hProduct := mul_nonneg hc (hF (τ ω) ω)
    change (0 : ℝ) ≤ R ω at hr
    rw [add_mul, one_mul]
    exact (le_add_of_nonneg_right hProduct).trans (le_add_of_nonneg_right hr)

end LevyProbe
