module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support

/-! One fixed smooth cutoff and its scaled copies in the shift statistic. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace LevyProbe

def unitShiftBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

/-- The bump is one on the inner radius and zero outside twice that radius. -/
def scaledShiftCutoff (r : ℝ) (x : ℝ) : ℝ := unitShiftBump (x/r)

theorem contDiff_scaledShiftCutoff (r : ℝ) : ContDiff ℝ ∞ (scaledShiftCutoff r) := by
  have h : ContDiff ℝ ∞ (unitShiftBump : ℝ → ℝ) := unitShiftBump.contDiff
  exact h.comp (contDiff_id.div_const r)

theorem scaledShiftCutoff_mem_Icc (r x : ℝ) : scaledShiftCutoff r x ∈ Icc (0 : ℝ) 1 :=
  ⟨unitShiftBump.nonneg, unitShiftBump.le_one⟩

theorem even_scaledShiftCutoff (r : ℝ) : Function.Even (scaledShiftCutoff r) := by
  intro x
  simp only [scaledShiftCutoff, neg_div]
  exact unitShiftBump.neg _

theorem scaledShiftCutoff_eq_one {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r) :
    scaledShiftCutoff r x = 1 := by
  apply unitShiftBump.one_of_mem_closedBall
  change dist (x/r) 0 ≤ 1
  rwa [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr, div_le_one hr]

theorem scaledShiftCutoff_eq_zero {r x : ℝ} (hr : 0 < r) (hx : 2*r ≤ |x|) :
    scaledShiftCutoff r x = 0 := by
  apply unitShiftBump.zero_of_le_dist
  change 2 ≤ dist (x/r) 0
  rwa [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr, le_div_iff₀ hr]

theorem tsupport_scaledShiftCutoff_subset {r : ℝ} (hr : 0 < r) :
    tsupport (scaledShiftCutoff r) ⊆ Icc (-(2*r)) (2*r) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply abs_le.mp
  by_contra! h
  exact hx (scaledShiftCutoff_eq_zero hr h.le)

theorem hasCompactSupport_scaledShiftCutoff {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (scaledShiftCutoff r) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_scaledShiftCutoff_subset hr)

theorem eventuallyEq_one_scaledShiftCutoff {r x : ℝ} (hr : 0 < r) (hx : |x| < r) :
    scaledShiftCutoff r =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [(continuous_abs.continuousAt (x := x)).eventually (Iio_mem_nhds hx)] with y hy
  exact scaledShiftCutoff_eq_one hr hy.le

theorem eventuallyEq_zero_scaledShiftCutoff {r x : ℝ} (hr : 0 < r) (hx : 2*r < |x|) :
    scaledShiftCutoff r =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(continuous_abs.continuousAt (x := x)).eventually (Ioi_mem_nhds hx)] with y hy
  exact scaledShiftCutoff_eq_zero hr hy.le

/-- The slope of the inner cutoff on radius `r` costs only one inverse
power of that radius, uniformly over all choices of the radius. -/
theorem exists_deriv_scaledShiftCutoff_le :
    ∃ C > 0, ∀ r > 0, ∀ x, |deriv (scaledShiftCutoff r) x| ≤ C/r := by
  let f : ℝ → ℝ := unitShiftBump
  have hDiff : ContDiff ℝ ∞ f := unitShiftBump.contDiff
  have hComp : HasCompactSupport f := unitShiftBump.hasCompactSupport
  have hD := contDiff_infty_iff_deriv.mp hDiff
  obtain ⟨C,hC⟩ := hComp.deriv.exists_bound_of_continuous hD.2.continuous
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C+1, by positivity, ?_⟩
  intro r hr x
  have hScale : HasDerivAt (fun y : ℝ => y/r) r⁻¹ x := by
    simpa only [id_eq, one_div] using (hasDerivAt_id x).div_const r
  have h := ((hD.1 (x/r)).hasDerivAt.comp x hScale).deriv
  change deriv (scaledShiftCutoff r) x = deriv f (x/r)*r⁻¹ at h
  rw [h, abs_mul, abs_of_pos (inv_pos.mpr hr), ← div_eq_mul_inv]
  have hx : |deriv f (x/r)| ≤ C := by simpa only [Real.norm_eq_abs] using hC (x/r)
  exact div_le_div_of_nonneg_right (hx.trans (le_add_of_nonneg_right zero_le_one)) hr.le

end LevyProbe
