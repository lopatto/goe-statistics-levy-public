module

public import Gaussian.MatrixBrownianDyadicGrid
public import Gaussian.MatrixBrownianLinearRefinement

/-! Exact comparison of predictable trace sums on nested dyadic grids. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Rigidity Set
open scoped BigOperators NNReal

namespace LevyProbe

private theorem matrixBrownianDyadicTime_eq_last_of_le {T : ℝ≥0} {k j : ℕ} (hj : 2^k ≤ j) :
    matrixBrownianDyadicTime T k j = T := by
  unfold matrixBrownianDyadicTime
  rw [min_eq_right hj, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]

private theorem matrixBrownianDyadicTime_refine_all (T : ℝ≥0) (k d j : ℕ) :
    matrixBrownianDyadicTime T (k+d) (j*2^d) = matrixBrownianDyadicTime T k j := by
  rcases le_total j (2^k) with h | h
  · exact matrixBrownianDyadicTime_refine T d h
  · have hf : (2:ℕ)^(k+d) ≤ j*2^d := by rw [pow_add]; exact Nat.mul_le_mul_right _ h
    rw [matrixBrownianDyadicTime_eq_last_of_le hf, matrixBrownianDyadicTime_eq_last_of_le h]

/-- The coarse left endpoint associated with a fine index has already been observed. -/
theorem matrixBrownianDyadicTime_coarse_le (T : ℝ≥0) (k d j : ℕ) :
    matrixBrownianDyadicTime T k (j/2^d) ≤ matrixBrownianDyadicTime T (k+d) j := by
  rw [← matrixBrownianDyadicTime_refine_all T k d (j/2^d)]
  exact monotone_matrixBrownianDyadicTime T (k+d) (Nat.div_mul_le_self j (2^d))

/-- A coarse left endpoint is separated from its fine observation by at most one coarse mesh. -/
theorem matrixBrownianDyadicTime_sub_coarse_le (T : ℝ≥0) (k d j : ℕ) :
    matrixBrownianDyadicTime T (k+d) j - matrixBrownianDyadicTime T k (j/2^d) ≤ T/(2:ℝ≥0)^k := by
  let q := j/2^d
  have hj : j ≤ (q+1)*2^d := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^d)).1
    (Nat.lt_succ_self q) |>.le
  have hRight : matrixBrownianDyadicTime T (k+d) j ≤ matrixBrownianDyadicTime T k (q+1) := by
    rw [← matrixBrownianDyadicTime_refine_all T k d (q+1)]
    exact monotone_matrixBrownianDyadicTime T (k+d) hj
  change _ - matrixBrownianDyadicTime T k q ≤ _
  refine (tsub_le_tsub_right hRight _).trans ?_
  by_cases hq : q < (2:ℕ)^k
  · rw [matrixBrownianDyadicTime_step T hq]
  · have hq' := Nat.le_of_not_gt hq
    rw [matrixBrownianDyadicTime_eq_last_of_le (T := T) (hq'.trans (Nat.le_succ q)),
      matrixBrownianDyadicTime_eq_last_of_le (T := T) hq', tsub_self]
    exact zero_le

/-- The times of a dyadic deterministic grid translated to start at `s`. -/
def matrixBrownianShiftedDyadicTime (s T : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  s + matrixBrownianDyadicTime T k j

theorem monotone_matrixBrownianShiftedDyadicTime (s T : ℝ≥0) (k : ℕ) :
    Monotone (matrixBrownianShiftedDyadicTime s T k) := fun _ _ hj =>
  add_le_add le_rfl (monotone_matrixBrownianDyadicTime T k hj)

theorem matrixBrownianShiftedDyadicTime_coarse_le (s T : ℝ≥0) (k d j : ℕ) :
    matrixBrownianShiftedDyadicTime s T k (j/2^d) ≤ matrixBrownianShiftedDyadicTime s T (k+d) j :=
  add_le_add le_rfl (matrixBrownianDyadicTime_coarse_le T k d j)

/-- Carry a predictable coarse-grid test to a finer grid by freezing it throughout its coarse step. -/
def matrixBrownianDyadicRefinedTest {n : ℕ} (s T : ℝ≥0) (k d : ℕ)
    (A : ∀ i, MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T k i) → Herm ℝ n)
    (j : ℕ) (p : MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T (k+d) j)) : Herm ℝ n :=
  A (j/2^d) (matrixBrownianRestrictPast (matrixBrownianShiftedDyadicTime_coarse_le s T k d j) p)

theorem measurable_matrixBrownianDyadicRefinedTest {n : ℕ} (s T : ℝ≥0) (k d : ℕ)
    {A : ∀ i, MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T k i) → Herm ℝ n}
    (hA : ∀ i, Measurable (A i)) (j : ℕ) : Measurable (matrixBrownianDyadicRefinedTest s T k d A j) :=
  (hA (j/2^d)).comp (measurable_matrixBrownianRestrictPast (matrixBrownianShiftedDyadicTime_coarse_le s T k d j))

private theorem matrixBrownianDyadicRefinedTest_eq {n : ℕ} (s T : ℝ≥0) (k d : ℕ)
    (A : ∀ i, MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T k i) → Herm ℝ n)
    {i j : ℕ} (h : j/2^d = i)
    (hle : matrixBrownianShiftedDyadicTime s T k i ≤ matrixBrownianShiftedDyadicTime s T (k+d) j)
    (p : MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T (k+d) j)) :
    matrixBrownianDyadicRefinedTest s T k d A j p = A i (matrixBrownianRestrictPast hle p) := by
  subst i
  rfl

private theorem sum_range_mul_blocks (f : ℕ → ℝ) (m w : ℕ) :
    (∑ j ∈ Finset.range (m*w), f j) = ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range w, f (i*w+r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- The trace sum of coarse predictable tests is exactly their trace sum on any finer dyadic
level after freezing each coarse test through its refined subintervals. -/
theorem matrixBrownianLinearIncrement_dyadic_refine {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (s T : ℝ≥0) (k d : ℕ)
    (A : ∀ i, MatrixBrownianPast n (matrixBrownianShiftedDyadicTime s T k i) → Herm ℝ n)
    (ω : Ω) :
    let t := matrixBrownianShiftedDyadicTime s T k
    let u := matrixBrownianShiftedDyadicTime s T (k+d)
    (∑ i ∈ Finset.range ((2:ℕ)^k), matrixBrownianLinearIncrement B H₀ (t i) (t (i+1)-t i) (A i) ω) =
      ∑ j ∈ Finset.range ((2:ℕ)^(k+d)), matrixBrownianLinearIncrement B H₀ (u j) (u (j+1)-u j)
        (matrixBrownianDyadicRefinedTest s T k d A j) ω := by
  intro t u
  let w : ℕ := 2^d
  have hw : 0 < w := by unfold w; positivity
  have hu : Monotone u := monotone_matrixBrownianShiftedDyadicTime s T (k+d)
  have hRef (i : ℕ) : u (i*w) = t i :=
    congrArg (s + ·) (matrixBrownianDyadicTime_refine_all T k d i)
  rw [pow_add, sum_range_mul_blocks]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v (r : ℕ) := u (i*w+r)
  have hv : Monotone v := fun a b hab => hu (Nat.add_le_add_left hab _)
  have hStart : v 0 = t i := by unfold v; rw [Nat.add_zero, hRef]
  have hEnd : v w = t (i+1) := by unfold v; rw [← Nat.succ_mul, hRef]
  have hL (r : ℕ) : t i ≤ v r := by rw [← hStart]; exact hv (Nat.zero_le r)
  let C (r : ℕ) (p : MatrixBrownianPast n (v r)) := A i (matrixBrownianRestrictPast (hL r) p)
  have hSum := sum_matrixBrownianLinearIncrement_frozen_grid_of_start_eq B H₀ v hv w hStart (A i) ω
  have hSum' : (∑ r ∈ Finset.range w, matrixBrownianLinearIncrement B H₀ (v r) (v (r+1)-v r) (C r) ω) =
      matrixBrownianLinearIncrement B H₀ (t i) (v w-t i) (A i) ω := hSum
  rw [hEnd] at hSum'
  rw [← hSum']
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r < w := Finset.mem_range.1 hr
  have hIndex : (i*w+r)/w = i := by
    rw [Nat.add_comm (i*w) r, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hr', Nat.zero_add]
  have hStep : v (r+1) = u (i*w+r+1) := by unfold v; rw [Nat.add_assoc]
  have hTest : C r = matrixBrownianDyadicRefinedTest s T k d A (i*w+r) := by
    funext p
    exact (matrixBrownianDyadicRefinedTest_eq s T k d A hIndex (hL r) p).symm
  rw [hStep, hTest]

end LevyProbe
