module

public import Gaussian.ShortRangeFiniteSpeedWeightScale

/-! High-probability rigidity gives the small step needed by the exponential rate estimate. -/

@[expose] public section

namespace LevyProbe

/-- A reference spacing of at most (S/N) per label and a rigidity error of at most
(R/N) make the cutoff weight vary by at most the prescribed unit increment. -/
theorem shortRange_finiteSpeed_small_weight_step {N R W S slope E : ℝ}
    (hN : 0 < N) (hR : 0 < R) (hW : 0 < W)
    (hSlope : slope ≤ S/N) (hE : E ≤ R/N) (hBudget : S+2 ≤ 2*W) :
    (N/(R*W))*(slope*R+2*E)/2 ≤ 1 := by
  have hP : 0 < R*W := mul_pos hR hW
  have hZ : 0 ≤ N/(R*W) := (div_pos hN hP).le
  have hGeom : slope*R+2*E ≤ (S+2)*R/N := by
    have hS := mul_le_mul_of_nonneg_right hSlope hR.le
    have hS' : (S/N)*R+2*(R/N) = (S+2)*R/N := by ring
    exact (add_le_add hS (mul_le_mul_of_nonneg_left hE (by norm_num))).trans_eq hS'
  have hEq : (N/(R*W))*((S+2)*R/N)/2 = (S+2)/(2*W) := by
    field_simp [hN.ne',hR.ne',hW.ne']
  calc
    _ ≤ (N/(R*W))*((S+2)*R/N)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGeom hZ) (by norm_num)
    _ = (S+2)/(2*W) := hEq
    _ ≤ 1 := (div_le_one₀ (by positivity)).2 hBudget

/-- The physical ramp width (R/N) converts the smooth cutoff curvature bound
to a dimension-free contribution to the finite-speed drift budget. -/
theorem shortRange_finiteSpeed_curvature_scale {N R K C : ℝ}
    (hN : 0 < N) (hR : 0 < R) (hK : K ≤ C/(R/N)) :
    K*R/N ≤ C := by
  rw [mul_div_assoc]
  exact (le_div_iff₀ (div_pos hR hN)).mp hK

end LevyProbe
