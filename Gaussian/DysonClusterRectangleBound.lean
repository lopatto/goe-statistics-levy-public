module

public import Gaussian.DysonClusterGridStep
import Mathlib.Tactic.Ring

/-! The radial drift rectangle error is controlled by the sum of the coordinate errors. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- On bounded positions, the derivative-weighted radial rectangle error is
at most a fixed multiple of the coordinate rectangle errors. -/
theorem abs_dysonClusterDriftRectangle_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ℝ → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hf : ∀ x, |deriv f x| ≤ M) (h : ℝ) (x d r : ι → ℝ) (hx : ‖x‖ ≤ K) :
    |dysonClusterDriftRectangle f h x d r| ≤
      (M*(4*(Fintype.card ι:ℝ)*K))*(∑ i, |d i-h*r i|) := by
  have hC : 0 ≤ (4*(Fintype.card ι:ℝ)) := by positivity
  have hNorm : ‖d-h • r‖ ≤ ∑ i, |d i-h*r i| := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (d i-h*r i))).mpr
    intro i
    simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using
      (Finset.single_le_sum (f := fun j => |d j-h*r j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i))
  have hDot := abs_dysonClusterCenteredDot_le x (d-h • r)
  have hD : |2*dysonClusterCenteredDot x (d-h • r)| ≤
      (4*(Fintype.card ι:ℝ)*K)*(∑ i, |d i-h*r i|) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2*((2*(Fintype.card ι:ℝ))*‖x‖*‖d-h • r‖) :=
        mul_le_mul_of_nonneg_left hDot (by norm_num)
      _ = (4*(Fintype.card ι:ℝ)*‖x‖)*‖d-h • r‖ := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hx hC) hNorm (norm_nonneg _) (mul_nonneg hC hK)
  unfold dysonClusterDriftRectangle
  rw [abs_mul]
  exact (mul_le_mul (hf _) hD (abs_nonneg _) hM).trans_eq (by ring)

end LevyProbe
