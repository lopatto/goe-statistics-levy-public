module

public import Gaussian.ShortRangeForcedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Drift pairing on close edges in the homogenization energy inequality. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: symmetrize the close-edge drift and
separate the difference of the errors from the difference of the sampled
first derivatives (LSY v4 (3.134)). -/
theorem sum_mul_nearDrift_eq (A : ι → ι → ℝ) (v g : ι → ℝ)
    (hAnti : ∀ i j, A j i = -A i j) :
    (∑ i, v i * g i * ∑ j, A i j) =
      (1 / 2) * (∑ i, ∑ j, (v i - v j) * g i * A i j) +
        (1 / 2) * (∑ i, ∑ j, v i * (g i - g j) * A i j) := by
  have hSwap : (∑ i, ∑ j, v j * g i * A i j) = -(∑ i, ∑ j, v i * g j * A i j) := by
    rw [Finset.sum_comm (f := fun i j => v j * g i * A i j)]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hAnti i j, mul_neg]
  have hLeft : (∑ i, v i * g i * ∑ j, A i j) = ∑ i, ∑ j, v i * g i * A i j := by
    simp only [Finset.mul_sum]
  have hFirst : (∑ i, ∑ j, (v i - v j) * g i * A i j) =
      (∑ i, ∑ j, v i * g i * A i j) - (∑ i, ∑ j, v j * g i * A i j) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hSecond : (∑ i, ∑ j, v i * (g i - g j) * A i j) =
      (∑ i, ∑ j, v i * g i * A i j) - (∑ i, ∑ j, v i * g j * A i j) := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hLeft, hFirst, hSecond, hSwap]
  ring

/-- `universalityperturbation2`: the near drift is absorbed into a
chosen part of the Dirichlet energy, with remainders controlled by the
squared derivative and the local second derivative envelope.
Taking `A i j` to be the supported inverse gap gives LSY v4 (3.136). -/
theorem abs_sum_mul_nearDrift_le (A : ι → ι → ℝ) (v g curvature degree : ι → ℝ)
    (hAnti : ∀ i j, A j i = -A i j) {ε : ℝ} (hε : 0 < ε)
    (hCount : ∀ i, ((Finset.univ.filter (fun j => A i j ≠ 0)).card : ℝ) ≤ degree i)
    (hCurvature : ∀ i, 0 ≤ curvature i)
    (hLocal : ∀ i j, A i j ≠ 0 → |(g i - g j) * A i j| ≤ curvature i) :
    |∑ i, v i * g i * ∑ j, A i j| ≤
      (ε / 2) * shortRangeDirichletEnergy (fun i j => (A i j)^2) v +
        (∑ i, degree i * (g i)^2) / (8 * ε) +
        (1 / 2) * (∑ i, degree i * (|v i| * curvature i)) := by
  classical
  let J (i : ι) := Finset.univ.filter (fun j => A i j ≠ 0)
  have hOne (i : ι) : |∑ j, (v i - v j) * g i * A i j| ≤
      ε * (∑ j, (A i j)^2 * (v j - v i)^2) + degree i * ((g i)^2 / (4 * ε)) := by
    have hRemove : (∑ j ∈ J i, (v i - v j) * g i * A i j) =
        ∑ j, (v i - v j) * g i * A i j := Finset.sum_subset (Finset.filter_subset _ _) (by
      intro j _ hj
      have h : A i j = 0 := by simpa [J] using hj
      simp [h])
    have hEdge (j : ι) : |(v i - v j) * g i * A i j| ≤
        ε * ((A i j)^2 * (v j - v i)^2) + (g i)^2 / (4 * ε) := by
      have hScale : 0 < 4 * ε := mul_pos (by norm_num) hε
      rw [show (v i - v j) * g i * A i j = ((v i - v j) * A i j) * g i by ring,
        abs_mul]
      apply le_of_mul_le_mul_right _ hScale
      rw [add_mul, div_mul_cancel₀ _ hScale.ne', ← sq_abs (g i)]
      have hSq : (|(v i - v j) * A i j|)^2 = (A i j)^2 * (v j - v i)^2 := by
        rw [sq_abs, mul_pow]
        ring
      nlinarith only [sq_nonneg (2 * ε * |(v i - v j) * A i j| - |g i|),
        congrArg (fun x : ℝ => 4 * ε^2 * x) hSq]
    rw [← hRemove]
    calc
      _ ≤ ∑ j ∈ J i, |(v i - v j) * g i * A i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ J i, (ε * ((A i j)^2 * (v j - v i)^2) + (g i)^2 / (4 * ε)) :=
        Finset.sum_le_sum fun j _ => hEdge j
      _ = ε * (∑ j ∈ J i, (A i j)^2 * (v j - v i)^2) +
          ((J i).card : ℝ) * ((g i)^2 / (4 * ε)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) hε.le)
        (mul_le_mul_of_nonneg_right (hCount i) (by positivity))
  have hTwo (i : ι) : |∑ j, v i * (g i - g j) * A i j| ≤ degree i * (|v i| * curvature i) := by
    have hRemove : (∑ j ∈ J i, v i * (g i - g j) * A i j) =
        ∑ j, v i * (g i - g j) * A i j := Finset.sum_subset (Finset.filter_subset _ _) (by
      intro j _ hj
      have h : A i j = 0 := by simpa [J] using hj
      simp [h])
    rw [← hRemove]
    calc
      _ ≤ ∑ j ∈ J i, |v i * (g i - g j) * A i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ J i, |v i| * curvature i := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_left (hLocal i j (Finset.mem_filter.mp hj).2) (abs_nonneg _)
      _ = ((J i).card : ℝ) * (|v i| * curvature i) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCount i) (mul_nonneg (abs_nonneg _) (hCurvature i))
  rw [sum_mul_nearDrift_eq A v g hAnti, ← mul_add, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hSum : |(∑ i, ∑ j, (v i - v j) * g i * A i j) + (∑ i, ∑ j, v i * (g i - g j) * A i j)| ≤
      (∑ i, (ε * (∑ j, (A i j)^2 * (v j - v i)^2) + degree i * ((g i)^2 / (4 * ε)))) +
        ∑ i, degree i * (|v i| * curvature i) :=
    (abs_add_le _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hOne i))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hTwo i)))
  refine (mul_le_mul_of_nonneg_left hSum (by norm_num)).trans_eq ?_
  rw [Finset.sum_add_distrib]
  rw [show (∑ i, degree i * ((g i)^2 / (4 * ε))) = (∑ i, degree i * (g i)^2) / (4 * ε) by
    simp only [div_eq_mul_inv, mul_assoc, Finset.sum_mul]]
  simp only [← Finset.mul_sum, div_eq_mul_inv, mul_inv, shortRangeDirichletEnergy]
  ring

end LevyProbe
