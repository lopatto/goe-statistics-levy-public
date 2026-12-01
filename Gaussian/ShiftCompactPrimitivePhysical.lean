module

public import Gaussian.ShiftCompactPrimitive
public import Gaussian.ShiftSmoothCutoff
public import Gaussian.TruncatedCauchyLabelPrimitive
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The compact shift test in the physical GOE energy coordinate. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff NNReal

namespace LevyProbe

/-- Derivatives in the physical coordinate have one factor of the scale
for each derivative. -/
theorem derivs_comp_mul_left_real (ρ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y => f (ρ*y)) x = ρ*deriv f (ρ*x) ∧
      deriv (deriv (fun y => f (ρ*y))) x = ρ^2*deriv (deriv f) (ρ*x) := by
  have h₁ (x : ℝ) : deriv (fun y => f (ρ*y)) x = ρ*deriv f (ρ*x) := by
    simpa only [smul_eq_mul] using deriv_comp_mul_left ρ f x
  refine ⟨h₁ x,?_⟩
  have h₂ : deriv (fun y => deriv f (ρ*y)) x = ρ*deriv (deriv f) (ρ*x) := by
    simpa only [smul_eq_mul] using deriv_comp_mul_left ρ (deriv f) x
  rw [funext h₁, deriv_const_mul_field, h₂, pow_two, mul_assoc]

/-- The exact Jacobian gives the corresponding L¹ scales for the test,
its slope, and its second derivative. -/
theorem integral_abs_derivs_comp_mul_left_real {ρ : ℝ} (hρ : 0 < ρ) (f : ℝ → ℝ) :
    let g := fun x => f (ρ*x)
    (∫ x, |g x|) = ρ⁻¹*(∫ x, |f x|) ∧
      (∫ x, |deriv g x|) = ∫ x, |deriv f x| ∧
      (∫ x, |deriv (deriv g) x|) = ρ*(∫ x, |deriv (deriv f) x|) := by
  intro g
  dsimp only [g]
  have hScale (u : ℝ → ℝ) : (∫ x, |u (ρ*x)|) = ρ⁻¹*(∫ x, |u x|) := by
    simpa only [abs_of_pos (inv_pos.mpr hρ), smul_eq_mul] using
      Measure.integral_comp_mul_left (fun x => |u x|) ρ
  have hg₁ (x : ℝ) := (derivs_comp_mul_left_real ρ f x).1
  have hg₂ (x : ℝ) := (derivs_comp_mul_left_real ρ f x).2
  refine ⟨hScale f, ?_, ?_⟩
  · simp_rw [hg₁,abs_mul,abs_of_pos hρ]
    rw [integral_const_mul,hScale,← mul_assoc,mul_inv_cancel₀ hρ.ne',one_mul]
  · simp_rw [hg₂,abs_mul,abs_of_nonneg (sq_nonneg ρ)]
    rw [integral_const_mul,hScale]
    field_simp [hρ.ne']

/-- Use the outer cutoff in unfolded coordinates, then evaluate at the
physical GOE energy. -/
def physicalShiftCutoffTest (ρ : ℝ) (χ p : ℝ → ℝ) (x : ℝ) : ℝ :=
  compactCutoffShiftPrimitive (scaledShiftCutoff (3*ρ)) χ p (ρ*x)

theorem contDiff_physicalShiftCutoffTest (ρ : ℝ) {χ p : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (physicalShiftCutoffTest ρ χ p) :=
  (contDiff_compactCutoffShiftPrimitive (contDiff_scaledShiftCutoff _) hχ hp).comp
    (contDiff_const.mul contDiff_id)

theorem physicalShiftCutoffTest_eq_zero {ρ x : ℝ} (hρ : 0 < ρ) (χ p : ℝ → ℝ) (hx : 6 ≤ |x|) :
    physicalShiftCutoffTest ρ χ p x = 0 := by
  have hOuter : 2*(3*ρ) ≤ |ρ*x| := by
    rw [abs_mul,abs_of_pos hρ,show 2*(3*ρ) = ρ*6 by ring]
    exact mul_le_mul_of_nonneg_left hx hρ.le
  simp only [physicalShiftCutoffTest,compactCutoffShiftPrimitive,Pi.mul_apply,
    scaledShiftCutoff_eq_zero (by positivity : 0 < 3*ρ) hOuter,zero_mul]

theorem tsupport_physicalShiftCutoffTest_subset {ρ : ℝ} (hρ : 0 < ρ) (χ p : ℝ → ℝ) :
    tsupport (physicalShiftCutoffTest ρ χ p) ⊆ Icc (-6 : ℝ) 6 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply abs_le.mp
  by_contra! hh
  exact hx (physicalShiftCutoffTest_eq_zero hρ χ p hh.le)

theorem hasCompactSupport_physicalShiftCutoffTest {ρ : ℝ} (hρ : 0 < ρ) (χ p : ℝ → ℝ) :
    HasCompactSupport (physicalShiftCutoffTest ρ χ p) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_physicalShiftCutoffTest_subset hρ χ p)

/-- On the full GOE spectral corridor the compactification leaves the
physical primitive exactly unchanged. -/
theorem physicalShiftCutoffTest_eq_primitive {ρ x : ℝ} (hρ : 0 < ρ) (χ p : ℝ → ℝ)
    (hx : |x| ≤ 3) :
    physicalShiftCutoffTest ρ χ p x = cutoffShiftPrimitive χ p (ρ*x) := by
  have hOuter : |ρ*x| ≤ 3*ρ := by
    rw [abs_mul,abs_of_pos hρ,mul_comm 3 ρ]
    exact mul_le_mul_of_nonneg_left hx hρ.le
  simp only [physicalShiftCutoffTest,compactCutoffShiftPrimitive,Pi.mul_apply,
    scaledShiftCutoff_eq_one (by positivity : 0 < 3*ρ) hOuter,one_mul]

theorem physicalShiftCutoffTest_labelDensity_eq_physical {time density cutoff : ℝ≥0}
    (hDensity : 0 < density) (χ : ℝ → ℝ) {x : ℝ} (hx : |x| ≤ 3) :
    physicalShiftCutoffTest (density : ℝ) χ (truncatedCauchyLabelDensity time density cutoff) x =
      cutoffShiftPrimitive (fun u => χ ((density : ℝ)*u))
        (truncatedCauchyLebesgueDensity time density cutoff) x := by
  rw [physicalShiftCutoffTest_eq_primitive (show 0 < (density : ℝ) from hDensity) _ _ hx,
    cutoffShiftPrimitive_truncatedCauchyLabelDensity_eq_physical hDensity]

/-- The slopes vanish around the two edges when the inner cutoff ends
strictly before the unit physical energy. -/
theorem derivs_physicalShiftCutoffTest_eq_zero {ρ r x : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 2*r < ρ) (hx₁ : 1 < |x|) (hx₃ : |x| < 3) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    deriv (physicalShiftCutoffTest ρ (scaledShiftCutoff r) p) x = 0 ∧
      deriv (deriv (physicalShiftCutoffTest ρ (scaledShiftCutoff r) p)) x = 0 := by
  have hOuter : |ρ*x| < 3*ρ := by
    rw [abs_mul,abs_of_pos hρ,mul_comm 3 ρ]
    exact mul_lt_mul_of_pos_left hx₃ hρ
  have hInner : 2*r < |ρ*x| := by
    rw [abs_mul,abs_of_pos hρ]
    exact hR.trans (lt_mul_of_one_lt_right hρ hx₁)
  have hl := derivs_compactCutoffShiftPrimitive_eq_zero (contDiff_scaledShiftCutoff (3*ρ))
    (contDiff_scaledShiftCutoff r) hp
    (eventuallyEq_one_scaledShiftCutoff (by positivity) hOuter)
    (eventuallyEq_zero_scaledShiftCutoff hr hInner)
  let f := compactCutoffShiftPrimitive (scaledShiftCutoff (3*ρ)) (scaledShiftCutoff r) p
  have h := derivs_comp_mul_left_real ρ f x
  change deriv (fun y => f (ρ*y)) x = 0 ∧ deriv (deriv (fun y => f (ρ*y))) x = 0
  rw [h.1,h.2,hl.1,hl.2,mul_zero,mul_zero]
  exact ⟨rfl,rfl⟩

end LevyProbe
