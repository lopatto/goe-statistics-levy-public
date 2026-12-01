module

public import Gaussian.DeformedShiftSchurScaleRatio

/-! The native moment constant has at most the kth power of the
specified local-law loss. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace LevyProbe

/-- The local-law loss is the only growing factor in the kth denominator
moment once the free density upper bound and k are fixed. -/
theorem deformedShiftSchur_momentCoefficient_le
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (k : ℕ) :
    let H := 2*Real.exp 1*(k.factorial : ℝ)*(200000:ℝ)^k
    let Gk := (Real.sqrt 2)^k*(∫ x : ℝ, |x|^k ∂gaussianReal 0 1)
    let C := (3:ℝ)^k*((2*K+2)^k+2^k+Gk+H*((Real.sqrt (M+1))^k+1))
    let C₀ := (3:ℝ)^k*(2^k+2^k+Gk+H*((Real.sqrt (M+1))^k+1))
    0 < C₀ ∧ C ≤ C₀*(K+1)^k := by
  intro H Gk C C₀
  have hG : 0 ≤ Gk := by
    unfold Gk
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)
  have hH : 0 ≤ H := by unfold H; positivity
  have hP : 1 ≤ (K+1)^k := one_le_pow₀ (by linarith only [hK])
  refine ⟨by unfold C₀; positivity,?_⟩
  have h2 : (2*K+2)^k = (2:ℝ)^k*(K+1)^k := by rw [show 2*K+2 = 2*(K+1) by ring,mul_pow]
  have hC' : 0 ≤ (2:ℝ)^k+Gk+H*((Real.sqrt (M+1))^k+1) := by positivity
  unfold C C₀
  rw [h2]
  calc
    _ ≤ (3:ℝ)^k*((2:ℝ)^k*(K+1)^k+
      ((2:ℝ)^k+Gk+H*((Real.sqrt (M+1))^k+1))) := by
        apply le_of_eq
        ring
    _ ≤ (3:ℝ)^k*((2:ℝ)^k*(K+1)^k+
      ((2:ℝ)^k+Gk+H*((Real.sqrt (M+1))^k+1))*(K+1)^k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add le_rfl (le_mul_of_one_le_right hC' hP)
    _ = _ := by ring

/-- The denominator floor keeps the same inverse square-root budget as
the native fluctuation scale. -/
theorem deformedShiftSchurScale_le_heightTime_floor
    {n t a A : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (ha : 0 < a) (hA : 1 ≤ A) :
    deformedShiftSchurScale n t a ≤ 4*A*(a+t*(1/A)/2)/Real.sqrt (n*a) := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hW := Real.sqrt_pos.2 (mul_pos hn ha)
  apply (le_div_iff₀ hW).2
  refine (deformedShiftSchurScale_mul_sqrt_le hn ht ha).trans ?_
  have h := mul_nonneg (sub_nonneg.2 hA) ha.le
  calc
    _ ≤ 4*A*a+2*t := by linarith only [h,ha]
    _ = _ := by field_simp [hA₀.ne']; ring

end LevyProbe
