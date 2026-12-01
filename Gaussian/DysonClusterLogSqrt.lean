module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact scalar first and second derivatives of the critical-radius barrier. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace LevyProbe

/-- The critical radial test before clipping. -/
def dysonClusterLogSqrt (c r : ℝ) : ℝ := Real.log r+c*Real.sqrt r

theorem deriv_dysonClusterLogSqrt (c : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (dysonClusterLogSqrt c) r = 1/r+c/(2*Real.sqrt r) := by
  have h := (Real.hasDerivAt_log hr.ne').add ((Real.hasDerivAt_sqrt hr.ne').const_mul c)
  change deriv (Real.log + fun t => c*Real.sqrt t) r = _
  rw [h.deriv]
  simp only [div_eq_mul_inv,one_mul]

theorem deriv_deriv_dysonClusterLogSqrt (c : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (dysonClusterLogSqrt c)) r = -1/r^2-c/(4*r*Real.sqrt r) := by
  have hEq : deriv (dysonClusterLogSqrt c) =ᶠ[𝓝 r] fun t => t⁻¹+c*(2*Real.sqrt t)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [deriv_dysonClusterLogSqrt c ht]
    simp only [div_eq_mul_inv,one_mul]
  rw [hEq.deriv_eq]
  have h₁ := (hasDerivAt_id r).inv hr.ne'
  have h₂ := (Real.hasDerivAt_sqrt hr.ne').const_mul (2:ℝ)
  have hR := Real.sqrt_pos.mpr hr
  have hInv := h₂.inv (mul_ne_zero (by norm_num) hR.ne')
  have hTot := h₁.add (hInv.const_mul c)
  change HasDerivAt (fun t => t⁻¹+c*(2*Real.sqrt t)⁻¹)
    (-1/r^2+c*(-(2*(1/(2*Real.sqrt r)))/(2*Real.sqrt r)^2)) r at hTot
  rw [hTot.deriv]
  have hSimp : -(2*(1/(2*Real.sqrt r)))/(2*Real.sqrt r)^2 = -(1/(4*r*Real.sqrt r)) := by
    rw [mul_pow,Real.sq_sqrt hr.le]
    field_simp [hr.ne',hR.ne']
    ring
  rw [hSimp]
  ring

theorem dysonClusterLogSqrt_le {c r s : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hrs : r ≤ s) :
    dysonClusterLogSqrt c r ≤ dysonClusterLogSqrt c s :=
  add_le_add (Real.log_le_log hr hrs) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrs) hc)

end LevyProbe
