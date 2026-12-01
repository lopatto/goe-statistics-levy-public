module

public import Gaussian.ShortRangeKernel

/-! Absolute row and column bounds for the finite Duhamel matrix products. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: one bound for the absolute sums of every
row and every column of a finite kernel or jump generator. -/
structure MatrixAbsSumBound (A : Matrix ι ι ℝ) (bound : ℝ) : Prop where
  nonneg : 0 ≤ bound
  row : ∀ i, (∑ j, |A i j|) ≤ bound
  column : ∀ j, (∑ i, |A i j|) ≤ bound

theorem MatrixAbsSumBound.entry {A : Matrix ι ι ℝ} {a : ℝ}
    (hA : MatrixAbsSumBound A a) (i j : ι) : |A i j| ≤ a :=
  (Finset.single_le_sum (f := fun k => |A i k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (hA.row i)

private theorem matrix_mul_row_abs_sum_le {A B : Matrix ι ι ℝ} {a b : ℝ}
    (hb : 0 ≤ b) (hA : ∀ i, (∑ j, |A i j|) ≤ a) (hB : ∀ i, (∑ j, |B i j|) ≤ b)
    (i : ι) : (∑ j, |(A * B) i j|) ≤ a * b := by
  calc
    _ ≤ ∑ j, ∑ k, |A i k| * |B k j| := by
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun k => A i k * B k j) Finset.univ
    _ = ∑ k, |A i k| * (∑ j, |B k j|) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ k, |A i k| * b :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
    _ = (∑ k, |A i k|) * b := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA i) hb

theorem MatrixAbsSumBound.mul {A B : Matrix ι ι ℝ} {a b : ℝ}
    (hA : MatrixAbsSumBound A a) (hB : MatrixAbsSumBound B b) :
    MatrixAbsSumBound (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.nonneg hB.nonneg, matrix_mul_row_abs_sum_le hB.nonneg hA.row hB.row, ?_⟩
  intro j
  have h := matrix_mul_row_abs_sum_le (A := Bᵀ) (B := Aᵀ) hA.nonneg hB.column hA.column j
  rw [← Matrix.transpose_mul] at h
  simpa only [Matrix.transpose_apply, mul_comm b a] using h

/-- `universalityperturbation2`: if the endpoints of a matrix product are
farther apart than the sum of the two radii, each possible intermediate
index crosses a far entry in one of the factors (LSY v4 (4.65)–(4.74)). -/
theorem MatrixAbsSumBound.abs_mul_entry_le_of_far {A B : Matrix ι ι ℝ} {a b : ℝ}
    (hA : MatrixAbsSumBound A a) (hB : MatrixAbsSumBound B b) (position : ι → ℝ)
    {radiusA radiusB tailA tailB : ℝ} (hTailA : 0 ≤ tailA) (hTailB : 0 ≤ tailB)
    (hFarA : ∀ i j, radiusA < |position i - position j| → |A i j| ≤ tailA)
    (hFarB : ∀ i j, radiusB < |position i - position j| → |B i j| ≤ tailB)
    (i j : ι) (hFar : radiusA + radiusB < |position i - position j|) :
    |(A * B) i j| ≤ tailA * b + tailB * a := by
  have hTerm (k : ι) : |A i k| * |B k j| ≤ tailA * |B k j| + tailB * |A i k| := by
    by_cases hA' : radiusA < |position i - position k|
    · exact (mul_le_mul_of_nonneg_right (hFarA i k hA') (abs_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg hTailB (abs_nonneg _)))
    · have hTriangle := abs_add_le (position i - position k) (position k - position j)
      rw [show position i - position k + (position k - position j) = position i - position j by ring]
        at hTriangle
      have hB' : radiusB < |position k - position j| := by
        linarith only [hFar, hTriangle, not_lt.mp hA']
      calc
        _ ≤ |A i k| * tailB := mul_le_mul_of_nonneg_left (hFarB k j hB') (abs_nonneg _)
        _ = tailB * |A i k| := mul_comm _ _
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hTailA (abs_nonneg _))
  calc
    _ ≤ ∑ k, |A i k| * |B k j| := by
      rw [Matrix.mul_apply]
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun k => A i k * B k j) Finset.univ
    _ ≤ ∑ k, (tailA * |B k j| + tailB * |A i k|) := Finset.sum_le_sum fun k _ => hTerm k
    _ = tailA * (∑ k, |B k j|) + tailB * (∑ k, |A i k|) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hB.column j) hTailA)
      (mul_le_mul_of_nonneg_left (hA.row i) hTailB)

/-- `universalityperturbation2`: positive conservative short-range
kernels have unit absolute row and column mass. -/
theorem ShortRangeKernelOn.absSumBound [DecidableEq ι]
    {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) :
    MatrixAbsSumBound (U s t) 1 := by
  refine ⟨zero_le_one, ?_, ?_⟩
  · intro i
    simp_rw [abs_of_nonneg (hU.nonneg hSym hRate hs ht i _)]
    exact (hU.sum_row hSym hRate hs ht i).le
  · intro j
    simp_rw [abs_of_nonneg (hU.nonneg hSym hRate hs ht _ j)]
    exact (hU.sum_column hSym hs ht j).le

end LevyProbe
