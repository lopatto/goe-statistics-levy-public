module

public import Gaussian.DeformedShiftVarianceContourGrowingHeatTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual growing heat primitive supplies the common central contour data. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff Interval NNReal

namespace LevyProbe

/-- The central contour sits in the plateau between the mesoscopic inner
cutoff and the distant compactification. This simultaneously supplies the
edge, vertical-cutoff, and horizontal trace conditions. -/
theorem exists_deformedShiftGrowingRawHeatProfileTest_central_contour_inputs
    {density : ℝ≥0} (hρ : 0 < density) :
    ∃ B > 0, ∀ (time cutoff : ℝ≥0) (rInner R r ell h : ℝ),
      0 < time → time ≤ 1 → time ≤ cutoff → (time:ℝ) ≤ rInner →
      1 ≤ R → 1 ≤ (density:ℝ)*R → 0 < r → r ≤ 1 → 2*rInner < (density:ℝ)*(r/4) →
      0 < ell → ell ≤ h → h < R →
      let f := deformedShiftGrowingRawHeatProfileTest time density cutoff rInner R
      let χ := scaledShiftCutoff R
      let a := -(r/4)
      let b := r/4
      ContDiff ℝ 2 f ∧ ContDiff ℝ 1 χ ∧ Function.Even χ ∧ (∀ x, |f x| ≤ 1) ∧
        deriv f a = 0 ∧ deriv f b = 0 ∧
        (∀ y ∈ [[ell,h]], χ y = 1) ∧ (∀ y ∈ [[ell,h]], deriv χ y = 0) ∧
        (∫ x in a..b, |deriv f x|) ≤ B ∧ (∫ x in a..b, |deriv (deriv f) x|) ≤ B/(time:ℝ) := by
  obtain ⟨B,hB,hNorm⟩ := exists_deformedShiftGrowingRawHeatProfileTest_variance_trace_bounds hρ
  refine ⟨B,hB,?_⟩
  intro time cutoff rInner R r ell h ht ht₁ htc hrᵢ hR₁ hρR hr hr₁ hInner hEll hEllh hhR f χ a b
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hρ₀ : 0 < (density:ℝ) := hρ
  obtain ⟨hf,hF,_,hNorm,hPlateau,_⟩ := hNorm time cutoff rInner R ht ht₁ htc hrᵢ hR hρR
  have hab : a ≤ b := by unfold a b; linarith only [hr]
  have ha : |a| = r/4 := by unfold a; rw [abs_neg,abs_of_pos (by positivity)]
  have hb : |b| = r/4 := by unfold b; rw [abs_of_pos (by positivity)]
  have hWidth : r/4 < R := by linarith only [hr₁,hR₁]
  have hInner' := (div_lt_iff₀ hρ₀).2 (hInner.trans_eq (mul_comm _ _))
  have ha₀ : deriv f a = 0 := (hPlateau a (ha.symm ▸ hInner') (ha.symm ▸ hWidth)).1
  have hb₀ : deriv f b = 0 := (hPlateau b (hb.symm ▸ hInner') (hb.symm ▸ hWidth)).1
  have hY (y : ℝ) (hy : y ∈ [[ell,h]]) : |y| < R := by
    rw [uIcc_of_le hEllh] at hy
    rw [abs_of_pos (hEll.trans_le hy.1)]
    exact hy.2.trans_lt hhR
  have hF₁ (y : ℝ) (hy : y ∈ [[ell,h]]) : χ y = 1 := scaledShiftCutoff_eq_one hR (hY y hy).le
  have hF₂ (y : ℝ) (hy : y ∈ [[ell,h]]) : deriv χ y = 0 :=
    (eventuallyEq_one_scaledShiftCutoff hR (hY y hy)).deriv_eq.trans (deriv_const y 1)
  refine ⟨hf.of_le (by simp),(contDiff_scaledShiftCutoff R).of_le (by simp),even_scaledShiftCutoff R,
    hF,ha₀,hb₀,hF₁,hF₂,?_⟩
  simpa only [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] using hNorm a b

end LevyProbe
