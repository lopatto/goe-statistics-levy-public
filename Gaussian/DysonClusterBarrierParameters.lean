module

public import Gaussian.DysonClusterBarrierCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The upper radius and coefficient for the critical collision barrier are fixed before the lower cutoff. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- At fixed noise and force scales, the upper small-radius cutoff and
log-square-root coefficient are independent of the lower cutoff. -/
theorem exists_dysonCluster_barrier_parameters {v F : ℝ} (hv : 0 < v) (hF : 0 ≤ F) :
    ∃ b > 0, ∃ c ≥ 0, 4*F ≤ c*v ∧ (∀ R ≤ b, F*Real.sqrt R ≤ v/2) := by
  let h := v/(2*(F+1))
  let b := h^2
  let c := 4*F/v
  have hden : 0 < 2*(F+1) := by positivity
  have hh : 0 < h := div_pos hv hden
  have hb : 0 < b := sq_pos_of_pos hh
  refine ⟨b,hb,c,div_nonneg (by positivity) hv.le,?_,?_⟩
  · have he : c*v = 4*F := by unfold c; field_simp [hv.ne']
    exact he.ge
  · intro R hR
    have hRoot := Real.sqrt_le_sqrt hR
    have hS : Real.sqrt b = h := Real.sqrt_sq hh.le
    have hF' : F*h ≤ v/2 := by
      unfold h
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      calc
        F*v ≤ F*v+v := le_add_of_nonneg_right hv.le
        _ = v/2*(2*(F+1)) := by ring
    rw [hS] at hRoot
    exact (mul_le_mul_of_nonneg_left hRoot hF).trans hF'

end LevyProbe
