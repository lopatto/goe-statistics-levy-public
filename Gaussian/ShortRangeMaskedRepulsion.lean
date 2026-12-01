module

public import Gaussian.ShortRangeReciprocalLipschitz
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounded globally Lipschitz extensions of a finite masked Dyson drift. -/

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace LevyProbe

def shortRangeCappedRepulsion {ι : Type*} (J : ι → Finset ι)
    (N g : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  N⁻¹ * ∑ j ∈ J i, shortRangeCappedReciprocal g (x i-x j)

theorem shortRangeCappedRepulsion_eq {ι : Type*} (J : ι → Finset ι)
    (N : ℝ) {g : ℝ} (hg : 0 < g) (x : ι → ℝ) (i : ι)
    (hGap : ∀ j ∈ J i, g ≤ |x i-x j|) :
    shortRangeCappedRepulsion J N g x i = N⁻¹ * ∑ j ∈ J i, (x i-x j)⁻¹ := by
  unfold shortRangeCappedRepulsion
  congr 1
  exact Finset.sum_congr rfl fun j hj => shortRangeCappedReciprocal_eq_inv hg (hGap j hj)

theorem norm_shortRangeCappedRepulsion_le {ι : Type*} [Fintype ι]
    (J : ι → Finset ι) {N g : ℝ} (hN : 0 < N) (hg : 0 < g) (x : ι → ℝ) :
    ‖shortRangeCappedRepulsion J N g x‖ ≤ N⁻¹*((Fintype.card ι:ℝ)*g⁻¹) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
  intro i
  rw [Real.norm_eq_abs,shortRangeCappedRepulsion,abs_mul,abs_inv,abs_of_pos hN]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ J i, g⁻¹ := Finset.sum_le_sum fun _ _ => abs_shortRangeCappedReciprocal_le hg _
    _ = ((J i).card:ℝ)*g⁻¹ := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (J i)) (inv_nonneg.mpr hg.le)

theorem lipschitzWith_shortRangeCappedRepulsion {ι : Type*} [Fintype ι]
    (J : ι → Finset ι) {N g : ℝ} (hN : 0 < N) (hg : 0 < g) :
    LipschitzWith ⟨N⁻¹*((Fintype.card ι:ℝ)*(2/g^2)),by positivity⟩
      (shortRangeCappedRepulsion J N g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  change ‖shortRangeCappedRepulsion J N g x-shortRangeCappedRepulsion J N g y‖ ≤
    (N⁻¹*((Fintype.card ι:ℝ)*(2/g^2)))*‖x-y‖
  have hGap (i j : ι) : |(x i-x j)-(y i-y j)| ≤ 2*‖x-y‖ := by
    have hu (k : ι) : |x k-y k| ≤ ‖x-y‖ := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) k
    rw [show (x i-x j)-(y i-y j) = (x i-y i) + -(x j-y j) by ring]
    have h := abs_add_le (x i-y i) (-(x j-y j))
    rw [abs_neg] at h
    rw [two_mul]
    exact h.trans (add_le_add (hu i) (hu j))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
  intro i
  simp only [Pi.sub_apply,Real.norm_eq_abs,shortRangeCappedRepulsion,← mul_sub,← Finset.sum_sub_distrib,
    abs_mul,abs_inv,abs_of_pos hN]
  rw [mul_assoc N⁻¹]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ J i, (2/g^2)*‖x-y‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (abs_shortRangeCappedReciprocal_sub_le hg _ _).trans <|
        (div_le_div_of_nonneg_right (hGap i j) (sq_nonneg g)).trans_eq (by ring)
    _ = (((J i).card:ℝ)*(2/g^2))*‖x-y‖ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (J i)) (by positivity)) (norm_nonneg _)

end LevyProbe
