module

public import Gaussian.DeformedShiftPhysicalPrimitive
public import Gaussian.DeformedShiftVarianceContourTraceWeights

/-! The growing physical test has uniformly bounded lower horizontal
trace norms and a gap between its bulk and remote derivative supports. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology Interval

namespace LevyProbe

theorem deformedShiftGrowingRawHeatProfileTest_eventuallyEq_raw
    (time density cutoff : ℝ≥0) (r : ℝ) {R x : ℝ} (hR : 0 < R) (hx : |x| < R) :
    deformedShiftGrowingRawHeatProfileTest time density cutoff r R =ᶠ[𝓝 x]
      goeShiftRawHeatProfileTest time density cutoff r := by
  filter_upwards [continuous_abs.continuousAt.eventually (Iio_mem_nhds hx)] with y hy
  exact deformedShiftGrowingRawHeatProfileTest_eq_raw time density cutoff r hR (le_of_lt hy)

theorem deformedShiftGrowingRawHeatProfileTest_eq_zero_with_derivs_of_outer
    (time density cutoff : ℝ≥0) (r : ℝ) {R x : ℝ} (hR : 0 < R) (hx : 2*R < |x|) :
    let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
    f x=0 ∧ deriv f x=0 ∧ deriv (deriv f) x=0 := by
  intro f
  have hZ : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventuallyEq_zero_scaledShiftCutoff hR hx] with y hy
    change scaledShiftCutoff R y*goeShiftRawHeatProfileTest time density cutoff r y = 0
    rw [hy,zero_mul]
  have hD : deriv f =ᶠ[𝓝 x] fun _ => 0 := hZ.deriv.trans
    (Filter.Eventually.of_forall fun y : ℝ => deriv_const y (0:ℝ))
  exact ⟨hZ.eq_of_nhds,hD.eq_of_nhds,hD.deriv_eq.trans (deriv_const x 0)⟩

theorem exists_deformedShiftGrowingRawHeatProfileTest_variance_trace_bounds
    {density : ℝ≥0} (hρ : 0 < density) :
    ∃ B > 0, ∀ (time cutoff : ℝ≥0) (r R : ℝ), 0 < time → time ≤ 1 → time ≤ cutoff →
      (time:ℝ) ≤ r → 0 < R → 1 ≤ (density:ℝ)*R →
      let f := deformedShiftGrowingRawHeatProfileTest time density cutoff r R
      ContDiff ℝ ∞ f ∧ (∀ x, |f x| ≤ 1) ∧ (∀ x, |deriv f x| ≤ B/(time:ℝ)) ∧
      (∀ a b, (∫ x in Icc a b, |deriv f x|) ≤ B ∧
        (∫ x in Icc a b, |deriv (deriv f) x|) ≤ B/(time:ℝ)) ∧
      (∀ x, 2*r/(density:ℝ) < |x| → |x| < R → deriv f x=0 ∧ deriv (deriv f) x=0) ∧
      ∀ (χ : ℝ → ℝ) (η : ℝ), |χ η| ≤ 1 → |η| ≤ (time:ℝ) →
        (∀ x, ‖helfferAlmostAnalytic f χ x η‖ ≤ 1+B) ∧
        ∀ a b, (∫ x in Icc a b, ‖helfferAlmostAnalytic (deriv f) χ x η‖) ≤ 2*B := by
  obtain ⟨B,hB,hNorm⟩ := exists_deformedShiftGrowingRawHeatProfileTest_norms hρ
  refine ⟨B,hB,?_⟩
  intro time cutoff r R ht ht₁ htc hr hR hR' f
  obtain ⟨hf,hfc,_,hSup,_,hL₁,hL₂,hGap,hOff,_⟩ := hNorm time cutoff r R ht ht₁ htc hr hR hR'
  have ht₀ : 0 < (time:ℝ) := ht
  have hρ₀ : 0 < (density:ℝ) := hρ
  have hf₁ : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf₂ : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hf₁).2
  have hI₁ : Integrable (fun x => |deriv f x|) :=
    hf₁.continuous.abs.integrable_of_hasCompactSupport hfc.deriv.abs
  have hI₂ : Integrable (fun x => |deriv (deriv f) x|) :=
    hf₂.continuous.abs.integrable_of_hasCompactSupport hfc.deriv.deriv.abs
  have hSup₁ (x : ℝ) : |deriv f x| ≤ B/(time:ℝ) := by
    let a := min (-(3*R)) x
    have ha : 2*R < |a| := by
      have h := min_le_left (-(3*R)) x
      exact (by linarith only [h,hR] : 2*R < -a).trans_le (neg_le_abs _)
    have hax : a ≤ x := min_le_right _ _
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=x)
      (fun y _ => (hf₁.differentiable (by simp) y).hasDerivAt) (hf₂.continuous.intervalIntegrable a x)
    rw [hOff a ha,sub_zero,intervalIntegral.integral_of_le hax] at hF
    rw [← hF,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    exact (setIntegral_le_integral hI₂ (ae_of_all _ fun _ => abs_nonneg _)).trans hL₂
  have hIntervals (a b : ℝ) :
      (∫ x in Icc a b, |deriv f x|) ≤ B ∧
        (∫ x in Icc a b, |deriv (deriv f) x|) ≤ B/(time:ℝ) :=
    ⟨(setIntegral_le_integral hI₁ (ae_of_all _ fun _ => abs_nonneg _)).trans hL₁,
      (setIntegral_le_integral hI₂ (ae_of_all _ fun _ => abs_nonneg _)).trans hL₂⟩
  have hPlateau (x : ℝ) (hIn : 2*r/(density:ℝ) < |x|) (hNear : |x| < R) :
      deriv f x=0 ∧ deriv (deriv f) x=0 := by
    have hPoint : 2*r < (density:ℝ)*|x| := by
      rw [mul_comm (density:ℝ) |x|]
      exact (div_lt_iff₀ hρ₀).mp hIn
    have hE : deriv f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (Iio_mem_nhds hNear),
        continuous_abs.continuousAt.eventually (Ioi_mem_nhds hIn)] with y hy₁ hy₂
      exact hGap y hy₁ (by rw [mul_comm (density:ℝ) |y|]; exact (div_lt_iff₀ hρ₀).mp hy₂)
    exact ⟨hGap x hNear hPoint,hE.deriv_eq.trans (deriv_const x 0)⟩
  refine ⟨hf,hSup,hSup₁,hIntervals,hPlateau,?_⟩
  intro χ η hχ hη
  have hInv : |η| *(B/(time:ℝ)) ≤ B := by
    refine (mul_le_mul_of_nonneg_right hη (by positivity)).trans_eq ?_
    field_simp [ht₀.ne']
  refine ⟨fun x => (norm_helfferAlmostAnalytic_le_abs_add hχ).trans
    (add_le_add (hSup x) ((mul_le_mul_of_nonneg_left (hSup₁ x) (abs_nonneg _)).trans hInv)),?_⟩
  intro a b
  exact (integral_norm_helfferAlmostAnalytic_horizontal_le hχ (hf₁.of_le (by simp))).trans
    ((add_le_add (hIntervals a b).1 ((mul_le_mul_of_nonneg_left (hIntervals a b).2 (abs_nonneg _)).trans hInv))
      |>.trans_eq (by ring))

end LevyProbe
