module

public import Gaussian.ShortRangeNearDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The close-edge comparison between a sampled generator and particle drift. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the first-order sampled-generator term
and the particle drift have the same sign in the energy error. Both are
absorbed into the close-edge Dirichlet energy. The remaining term is
controlled by the local Taylor bound (LSY v4 (3.128), (3.137) and (3.149)). -/
theorem abs_sum_mul_nearGenerator_sub_drift_le (A : ι → ι → ℝ)
    (z v f g curvature degree : ι → ℝ)
    (hAnti : ∀ i j, A j i = -A i j)
    (hGap : ∀ i j, A i j ≠ 0 → A i j * (z i - z j) = 1)
    {ε : ℝ} (hε : 0 < ε)
    (hCount : ∀ i, ((Finset.univ.filter (fun j => A i j ≠ 0)).card : ℝ) ≤ degree i)
    (hCurvature : ∀ i, 0 ≤ curvature i)
    (hLocal : ∀ i j, A i j ≠ 0 → |(g i - g j) * A i j| ≤ curvature i)
    (hTaylor : ∀ i j, A i j ≠ 0 →
      |f j - f i + g i * (z i - z j)| ≤ curvature i * (z i - z j)^2) :
    |∑ i, v i * (shortRangeGenerator (fun i j => (A i j)^2) f i - g i * ∑ j, A i j)| ≤
      ε * shortRangeDirichletEnergy (fun i j => (A i j)^2) v +
        (∑ i, degree i * (g i)^2) / (4 * ε) +
        2 * (∑ i, degree i * (|v i| * curvature i)) := by
  classical
  let R (i j : ι) := (A i j)^2 * (f j - f i + g i * (z i - z j))
  have hCancel (i j : ι) : (A i j)^2 * (z i - z j) = A i j := by
    by_cases h : A i j = 0
    · simp [h]
    · rw [pow_two, mul_assoc, hGap i j h, mul_one]
  have hSplit (i : ι) : shortRangeGenerator (fun i j => (A i j)^2) f i - g i * ∑ j, A i j =
      (∑ j, R i j) - 2 * (g i * ∑ j, A i j) := by
    unfold shortRangeGenerator R
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_add, mul_left_comm ((A i j)^2) (g i), hCancel]
    ring
  have hPoint (i j : ι) (h : A i j ≠ 0) : |R i j| ≤ curvature i := by
    unfold R
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (A i j)^2 * (curvature i * (z i - z j)^2) :=
        mul_le_mul_of_nonneg_left (hTaylor i j h) (sq_nonneg _)
      _ = curvature i * (A i j * (z i - z j))^2 := by ring
      _ = _ := by rw [hGap i j h, one_pow, mul_one]
  have hR (i : ι) : |∑ j, R i j| ≤ degree i * curvature i := by
    let J := Finset.univ.filter (fun j => A i j ≠ 0)
    have hRestrict : (∑ j ∈ J, R i j) = ∑ j, R i j := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have h : A i j = 0 := by simpa [J] using hj
      simp [R, h]
    rw [← hRestrict]
    calc
      _ ≤ ∑ j ∈ J, |R i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ J, curvature i := Finset.sum_le_sum fun j hj =>
        hPoint i j (Finset.mem_filter.mp hj).2
      _ = (J.card : ℝ) * curvature i := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCount i) (hCurvature i)
  have hWeightedR : |∑ i, v i * ∑ j, R i j| ≤ ∑ i, degree i * (|v i| * curvature i) := by
    calc
      _ ≤ ∑ i, |v i * ∑ j, R i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, degree i * (|v i| * curvature i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, mul_left_comm (degree i)]
        exact mul_le_mul_of_nonneg_left (hR i) (abs_nonneg _)
  have hDrift := abs_sum_mul_nearDrift_le A v g curvature degree hAnti hε hCount hCurvature hLocal
  simp_rw [hSplit, mul_sub, Finset.sum_sub_distrib]
  rw [show (∑ i, v i * (2 * (g i * ∑ j, A i j))) = 2 * ∑ i, v i * g i * ∑ j, A i j by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  calc
    _ ≤ |∑ i, v i * ∑ j, R i j| + 2 * |∑ i, v i * g i * ∑ j, A i j| := by
      simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sub_zero, zero_sub, abs_neg]
        using abs_sub_le (∑ i, v i * ∑ j, R i j) 0 (2 * ∑ i, v i * g i * ∑ j, A i j)
    _ ≤ _ := by
      have h := add_le_add hWeightedR (mul_le_mul_of_nonneg_left hDrift (by norm_num : (0 : ℝ) ≤ 2))
      calc
        _ ≤ _ := h
        _ = _ := by
          simp only [div_eq_mul_inv, mul_inv]
          ring

end LevyProbe
