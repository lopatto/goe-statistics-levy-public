module

public import Gaussian.DysonClusterQuadratic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact noise, drift and mixed parts of a cluster radius increment. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The centered coordinates of a cluster paired with a raw increment. -/
def dysonClusterCenteredDot (x y : ι → ℝ) : ℝ :=
  ∑ i, (x i-dysonClusterCenter x)*y i

omit [Nonempty ι] in
theorem dysonClusterCenteredDot_add (x y z : ι → ℝ) :
    dysonClusterCenteredDot x (y+z) = dysonClusterCenteredDot x y+dysonClusterCenteredDot x z := by
  simp only [dysonClusterCenteredDot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

omit [Nonempty ι] in
theorem dysonClusterCenteredDot_smul (x y : ι → ℝ) (c : ℝ) :
    dysonClusterCenteredDot x (fun i => c*y i) = c*dysonClusterCenteredDot x y := by
  rw [dysonClusterCenteredDot,dysonClusterCenteredDot,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Only the mixed term and the square of the drift increment remain after
separating the linear noise, pure quadratic noise and linear drift. -/
theorem dysonClusterRadiusSq_step (x b d : ι → ℝ) :
    dysonClusterRadiusSq (x+b+d)-dysonClusterRadiusSq x =
      2*dysonClusterCenteredDot x b+dysonClusterRadiusSq b+
      2*dysonClusterCenteredDot x d+
      (2*dysonClusterCenteredDot b d+dysonClusterRadiusSq d) := by
  have h₁ := dysonClusterRadiusSq_add x (b+d)
  have h₂ := dysonClusterRadiusSq_add b d
  change dysonClusterRadiusSq (x+(b+d)) =
    dysonClusterRadiusSq x+2*dysonClusterCenteredDot x (b+d)+dysonClusterRadiusSq (b+d) at h₁
  change dysonClusterRadiusSq (b+d) =
    dysonClusterRadiusSq b+2*dysonClusterCenteredDot b d+dysonClusterRadiusSq d at h₂
  rw [add_assoc,h₁,dysonClusterCenteredDot_add,h₂]
  ring

theorem abs_dysonClusterCenter_le (x : ι → ℝ) : |dysonClusterCenter x| ≤ ‖x‖ := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  change |(∑ i, x i)/n| ≤ ‖x‖
  rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
  calc
    _ ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, ‖x‖ := Finset.sum_le_sum fun i _ => by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n,mul_comm]

theorem abs_dysonClusterCenteredCoordinate_le (x : ι → ℝ) (i : ι) :
    |x i-dysonClusterCenter x| ≤ 2*‖x‖ := by
  have h : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  calc
    _ ≤ |x i|+|dysonClusterCenter x| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (x i) (-(dysonClusterCenter x))
    _ ≤ ‖x‖+‖x‖ := add_le_add h (abs_dysonClusterCenter_le x)
    _ = _ := by ring

theorem abs_dysonClusterCenteredDot_le (x y : ι → ℝ) :
    |dysonClusterCenteredDot x y| ≤ (2*(Fintype.card ι:ℝ))*‖x‖*‖y‖ := by
  unfold dysonClusterCenteredDot
  calc
    _ ≤ ∑ i, |(x i-dysonClusterCenter x)*y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (2*‖x‖)*‖y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (abs_dysonClusterCenteredCoordinate_le x i)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem dysonClusterRadiusSq_le (x : ι → ℝ) :
    dysonClusterRadiusSq x ≤ (4*(Fintype.card ι:ℝ))*‖x‖^2 := by
  unfold dysonClusterRadiusSq
  calc
    _ ≤ ∑ _ : ι, (2*‖x‖)^2 := Finset.sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_dysonClusterCenteredCoordinate_le x i) 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

end LevyProbe
