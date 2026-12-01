module

public import Gaussian.DeformedShiftVarianceContourLog
public import Gaussian.DeformedShiftVarianceContourArea

/-! Horizontal integration by parts against the logarithm controls the
exterior of the native bulk rectangle. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem hasDerivAt_helfferAlmostAnalytic_horizontal {f χ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x y : ℝ) :
    HasDerivAt (fun v => helfferAlmostAnalytic f χ v y)
      (helfferAlmostAnalytic (deriv f) χ x y) x := by
  have h₁ : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have h₀ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((hf.differentiable (by norm_num) x).hasDerivAt)
  have h₁' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((h₁.differentiable (by norm_num) x).hasDerivAt)
  unfold helfferAlmostAnalytic
  exact (h₀.fun_add (h₁'.const_mul ((y:ℂ)*Complex.I))).const_mul (χ y:ℂ)

theorem integral_Icc_helfferAlmostAnalytic_mul_deformedShiftVarianceContourPrimitive
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b y : ℝ} (hab : a ≤ b) (hy : y ≠ 0)
    {w : ℂ} (hw : w.im ≠ 0) :
    let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    let T (x : ℝ) := helfferAlmostAnalytic f χ x y
    let Q (x : ℝ) := deformedShiftVarianceContourLog u t (z x) w
    (∫ x in Icc a b, T x*deformedShiftVarianceContourPrimitive u t (z x) w) =
      T a*Q a-T b*Q b+
        ∫ x in Icc a b, helfferAlmostAnalytic (deriv f) χ x y*Q x := by
  intro z T Q
  let P (x : ℝ) := deformedShiftVarianceContourPrimitive u t (z x) w
  let T' (x : ℝ) := helfferAlmostAnalytic (deriv f) χ x y
  have hZ (x : ℝ) : (z x).im ≠ 0 := by simpa [z,Complex.mul_im] using hy
  have hZD (x : ℝ) : HasDerivAt z (1:ℂ) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).add_const ((y:ℂ)*Complex.I)
  have hQD (x : ℝ) : HasDerivAt Q (-P x) x := by
    have hBL := hasDerivAt_deformedShiftVarianceContourLog_first hn u ht (hZ x) hw
    have h := (hBL.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x (hZD x)
    simpa only [Q,P,Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul] using h
  have hTD (x : ℝ) : HasDerivAt T (T' x) x :=
    hasDerivAt_helfferAlmostAnalytic_horizontal hf x y
  have hTC : Continuous T := continuous_iff_continuousAt.mpr fun x => (hTD x).continuousAt
  have hQC : Continuous Q := continuous_iff_continuousAt.mpr fun x => (hQD x).continuousAt
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hT'C : Continuous T' := by
    unfold T' helfferAlmostAnalytic
    have := hf'.continuous
    have := hf'.continuous_deriv_one
    fun_prop
  let Z (x : ℝ) := (z x,w)
  have hZC : Continuous Z := (continuous_iff_continuousAt.mpr fun x => (hZD x).continuousAt).prodMk continuous_const
  have hPC : Continuous P :=
    (differentiableOn_deformedShiftVarianceContourKernels hn u ht).1.continuousOn.comp_continuous
      hZC (fun x => ⟨hZ x,hw⟩)
  have hTI : IntegrableOn (fun x => T' x*Q x) (Icc a b) :=
    (hT'C.mul hQC).continuousOn.integrableOn_compact isCompact_Icc
  have hPI : IntegrableOn (fun x => T x*P x) (Icc a b) :=
    (hTC.mul hPC).continuousOn.integrableOn_compact isCompact_Icc
  have hD (x : ℝ) : HasDerivAt (fun x => T x*Q x) (T' x*Q x-T x*P x) x := by
    simpa only [mul_neg,sub_eq_add_neg] using (hTD x).fun_mul (hQD x)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun x _ => hD x) (((hT'C.mul hQC).sub (hTC.mul hPC)).intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,integral_sub hTI hPI] at hFTC
  change (∫ x in Icc a b, T x*P x) = T a*Q a-T b*Q b+∫ x in Icc a b, T' x*Q x
  linear_combination -hFTC

end LevyProbe
