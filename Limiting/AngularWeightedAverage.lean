module

public import Limiting.AngularWeightedProfile

/-! Averaging profiles with fixed complex coefficients before applying probability bounds. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators Real

namespace LevyProbe

/-- Evaluation of the weighted derivative component at one direction. -/
def angularProfileDerivativeEval (x : AngularSegment) : AngularProfilePair →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ x).comp (ContinuousLinearMap.snd ℂ _ _)

@[simp] theorem angularProfileDerivativeEval_apply (x : AngularSegment) (F : AngularProfilePair) :
    angularProfileDerivativeEval x F = F.2 x :=
  rfl

/-- The normalized linear combination, where N is the matrix size before deleting sites. -/
def angularWeightedAverage {ι : Type*} [Fintype ι] (N : ℕ)
    (F : ι → AngularProfilePair) (w : ι → ℂ) : AngularProfilePair :=
  (N : ℂ)⁻¹ • ∑ j, w j • F j

theorem angularWeightedAverage_eval {ι : Type*} [Fintype ι] (N : ℕ)
    (F : ι → AngularProfilePair) (w : ι → ℂ) (L : AngularProfilePair →L[ℂ] ℂ) :
    L (angularWeightedAverage N F w) = (∑ j, L (F j) * w j) / (N : ℂ) := by
  unfold angularWeightedAverage
  rw [map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, div_eq_mul_inv]
  have h : (∑ j, w j * L (F j)) = ∑ j, L (F j) * w j := by
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [h, mul_comm]

/-- The average of the moduli of the weights controls its angular Hölder modulus. -/
theorem norm_angularWeightedAverage_eval_sub_le {ι : Type*} [Fintype ι] (N : ℕ)
    (F : ι → AngularProfilePair) (w : ι → ℂ)
    (L₁ L₂ : AngularProfilePair →L[ℂ] ℂ) {H : ℝ}
    (h : ∀ j, ‖L₁ (F j) - L₂ (F j)‖ ≤ H) :
    ‖L₁ (angularWeightedAverage N F w) - L₂ (angularWeightedAverage N F w)‖ ≤
      H * ((∑ j, ‖w j‖) / (N : ℝ)) := by
  rw [angularWeightedAverage_eval, angularWeightedAverage_eval, ← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [norm_div, Complex.norm_natCast]
  have hd : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (∑ j, ‖(L₁ (F j) - L₂ (F j)) * w j‖) / (N : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hd
    _ ≤ (∑ j, H * ‖w j‖) / (N : ℝ) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) hd
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

end LevyProbe
