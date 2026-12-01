module

public import Gaussian.MatrixBrownianGridIsometry

/-! Exact refinement identities for predictable linear observations of real matrix Brownian paths. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped BigOperators NNReal RealInnerProductSpace

namespace LevyProbe

/-- Restrict a matrix history through time `t` to an earlier ending time `s`. -/
def matrixBrownianRestrictPast {n : ℕ} {s t : ℝ≥0} (h : s ≤ t)
    (p : MatrixBrownianPast n t) : MatrixBrownianPast n s :=
  fun u => p ⟨u.val, u.property.trans h⟩

theorem measurable_matrixBrownianRestrictPast {n : ℕ} {s t : ℝ≥0} (h : s ≤ t) :
    Measurable (matrixBrownianRestrictPast (n := n) h) :=
  Measurable.of_eval fun u => measurable_pi_apply (⟨u.val, u.property.trans h⟩ : Iic t)

/-- Taking the real upper coordinates pairs linearly with a real symmetric test. -/
theorem inner_realUpperEntries_sub {n : ℕ} (A : Herm ℝ n)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    inner ℝ A (Herm.ofPair (realUpperEntries (X-Y))) =
      inner ℝ A (Herm.ofPair (realUpperEntries X)) - inner ℝ A (Herm.ofPair (realUpperEntries Y)) := by
  have h : symmetricFill (realUpperEntries (X-Y)) =
      symmetricFill (realUpperEntries X) - symmetricFill (realUpperEntries Y) := by
    ext i j
    exact Complex.sub_re _ _
  simp only [Herm.inner_eq_trace, toMatrix_ofPair_real_eq_symmetricFill]
  rw [h, Matrix.mul_sub, Matrix.trace_sub, map_sub]

/-- With the same test selected at the initial time, subdividing a deterministic Brownian
interval leaves the total linear observation exactly unchanged. -/
theorem sum_matrixBrownianLinearIncrement_frozen_grid {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ)
    (A : MatrixBrownianPast n (t 0) → Herm ℝ n) (ω : Ω) :
    let V (j : ℕ) (p : MatrixBrownianPast n (t j)) :=
      A (matrixBrownianRestrictPast (ht (Nat.zero_le j)) p)
    (∑ j ∈ Finset.range m, matrixBrownianLinearIncrement B H₀ (t j) (t (j+1)-t j) (V j) ω) =
      matrixBrownianLinearIncrement B H₀ (t 0) (t m-t 0) A ω := by
  intro V
  let X (u : ℝ≥0) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let A₀ := A (fun u => X u)
  let F (j : ℕ) := inner ℝ A₀ (Herm.ofPair (realUpperEntries (X (t j))))
  have hStep (j : ℕ) : matrixBrownianLinearIncrement B H₀ (t j) (t (j+1)-t j) (V j) ω =
      F (j+1) - F j := by
    unfold matrixBrownianLinearIncrement
    rw [add_tsub_cancel_of_le (ht (Nat.le_succ j))]
    exact inner_realUpperEntries_sub A₀ (X (t (j+1))) (X (t j))
  calc
    _ = ∑ j ∈ Finset.range m, (F (j+1) - F j) := Finset.sum_congr rfl fun j _ => hStep j
    _ = F m - F 0 := Finset.sum_range_sub F m
    _ = _ := by
      unfold matrixBrownianLinearIncrement
      rw [add_tsub_cancel_of_le (ht (Nat.zero_le m))]
      exact (inner_realUpperEntries_sub A₀ (X (t m)) (X (t 0))).symm

/-- The frozen refinement identity with a separately specified initial time. -/
theorem sum_matrixBrownianLinearIncrement_frozen_grid_of_start_eq {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) {s : ℝ≥0} (hs : t 0 = s)
    (A : MatrixBrownianPast n s → Herm ℝ n) (ω : Ω) :
    let V (j : ℕ) (p : MatrixBrownianPast n (t j)) :=
      A (matrixBrownianRestrictPast (hs ▸ ht (Nat.zero_le j)) p)
    (∑ j ∈ Finset.range m, matrixBrownianLinearIncrement B H₀ (t j) (t (j+1)-t j) (V j) ω) =
      matrixBrownianLinearIncrement B H₀ s (t m-s) A ω := by
  subst s
  exact sum_matrixBrownianLinearIncrement_frozen_grid B H₀ t ht m A ω

/-- On a common interval, subtracting predictable tests subtracts their linear observations. -/
theorem matrixBrownianLinearIncrement_sub_test {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s d : ℝ≥0) (A C : MatrixBrownianPast n s → Herm ℝ n) (ω : Ω) :
    matrixBrownianLinearIncrement B H₀ s d (fun p => A p - C p) ω =
      matrixBrownianLinearIncrement B H₀ s d A ω - matrixBrownianLinearIncrement B H₀ s d C ω := by
  simp only [matrixBrownianLinearIncrement, inner_sub_left]

/-- The exact real Itô isometry for the difference of two predictable trace sums on a common grid. -/
theorem integral_sq_matrixBrownianLinearIncrement_grid_difference {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ)
    {A C : ∀ j, MatrixBrownianPast n (t j) → Herm ℝ n}
    (hA : ∀ j, Measurable (A j)) (hC : ∀ j, Measurable (C j)) :
    let past (j : ℕ) (ω : Ω) (u : Iic (t j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    let d (j : ℕ) := t (j+1) - t j
    let Y (F : ∀ j, MatrixBrownianPast n (t j) → Herm ℝ n) (ω : Ω) :=
      ∑ j ∈ Finset.range m, matrixBrownianLinearIncrement B H₀ (t j) (d j) (F j) ω
    (∀ j < m, Integrable (fun ω => ‖A j (past j ω) - C j (past j ω)‖^2) P) →
    (∫ ω, (Y A ω - Y C ω)^2 ∂P) =
      ∑ j ∈ Finset.range m, (2*(d j : ℝ) / (n : ℝ)) *
        ∫ ω, ‖A j (past j ω) - C j (past j ω)‖^2 ∂P := by
  intro past d Y hInt
  let W (j : ℕ) (p : MatrixBrownianPast n (t j)) := A j p - C j p
  have hW (j : ℕ) : Measurable (W j) := (hA j).sub (hC j)
  have hY : (fun ω => Y A ω - Y C ω) = Y W := by
    funext ω
    unfold Y
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (matrixBrownianLinearIncrement_sub_test B H₀ (t j) (d j) (A j) (C j) ω).symm
  change (∫ ω, ((fun ω => Y A ω - Y C ω) ω)^2 ∂P) = _
  rw [hY]
  exact integral_sq_matrixBrownianLinearIncrement_grid hB hInd H₀ t ht m hW hInt

end LevyProbe
