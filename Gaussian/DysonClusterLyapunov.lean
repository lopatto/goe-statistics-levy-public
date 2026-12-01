module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Drift of the collision barrier for a critical Dyson cluster. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- For a cluster radius squared (R), quadratic variation rate (4vR),
and radial drift (vd+j), the function `log R + c * sqrt R` has nonnegative
generator near zero. A dimension of two suffices in the presence of an
arbitrary lower order force bounded below by `-F * sqrt R`. -/
theorem dyson_cluster_logSqrt_drift_nonneg {R v d j F c : ℝ}
    (hR : 0 < R) (hv : 0 < v) (hd : 2 ≤ d) (hc : 0 ≤ c)
    (hj : -F*Real.sqrt R ≤ j) (hsmall : F*Real.sqrt R ≤ v/2)
    (hComp : 4*F ≤ c*v) :
    (1/R+c/(2*Real.sqrt R))*(v*d+j) +
      (-1/R^2-c/(4*R*Real.sqrt R))*(4*v*R)/2 ≥ 0 := by
  let r := Real.sqrt R
  have hr : 0 < r := Real.sqrt_pos.2 hR
  have hr₂ : r^2 = R := Real.sq_sqrt hR.le
  have hcoef : 0 ≤ 1/R+c/(2*r) := by positivity
  have hlower : (1/R+c/(2*r))*(v*d-F*r) ≤ (1/R+c/(2*r))*(v*d+j) :=
    mul_le_mul_of_nonneg_left (by linarith only [hj]) hcoef
  have hB : 0 ≤ v*(d-2)/R := div_nonneg (mul_nonneg hv.le (sub_nonneg.mpr hd)) hR.le
  have hD : v/2 ≤ v*(d-1)-F*r := by
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hd 1) hv.le
    linarith only [h,hsmall]
  have hN : 0 ≤ -F+c*(v*(d-1)-F*r)/2 := by
    have h := mul_le_mul_of_nonneg_left hD hc
    linarith only [h,hComp]
  change 0 ≤ (1/R+c/(2*r))*(v*d+j) + (-1/R^2-c/(4*R*r))*(4*v*R)/2
  calc
    0 ≤ v*(d-2)/R + (-F+c*(v*(d-1)-F*r)/2)/r :=
      add_nonneg hB (div_nonneg hN hr.le)
    _ = (1/R+c/(2*r))*(v*d-F*r) + (-1/R^2-c/(4*R*r))*(4*v*R)/2 := by
      rw [← hr₂]
      field_simp [hr.ne']
      ring
    _ ≤ _ := add_le_add hlower le_rfl

end LevyProbe
