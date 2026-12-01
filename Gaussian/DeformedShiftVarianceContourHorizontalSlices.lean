module

public import Gaussian.DeformedShiftVarianceContourLogIBP
public import Gaussian.DeformedShiftVarianceContourLogTail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Quantitative horizontal integration by parts with either the
logarithm or the finite product trace. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped Interval

namespace LevyProbe

private theorem norm_integral_mul_le_sup_right {a b M : ℝ} {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hBound : ∀ x ∈ Icc a b, ‖g x‖ ≤ M) :
    ‖∫ x in Icc a b, f x*g x‖ ≤ (∫ x in Icc a b, ‖f x‖)*M := by
  have hI : IntegrableOn (fun x => f x*g x) (Icc a b) :=
    (hf.mul hg).continuousOn.integrableOn_compact isCompact_Icc
  have hF : IntegrableOn (fun x => ‖f x‖*M) (Icc a b) :=
    (hf.norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  calc
    _ ≤ ∫ x in Icc a b, ‖f x*g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Icc a b, ‖f x‖*M := by
      apply setIntegral_mono_on hI.norm hF measurableSet_Icc
      intro x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hBound x hx) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]

theorem norm_integral_helfferAlmostAnalytic_mul_deformedShiftVarianceContourPrimitive_le_of_log_bound
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b y M : ℝ} (hab : a ≤ b) (hy : y ≠ 0)
    {w : ℂ} (hw : w.im ≠ 0)
    (hBound : ∀ x ∈ Icc a b, ‖deformedShiftVarianceContourLog u t ((x:ℂ)+(y:ℂ)*Complex.I) w‖ ≤ M) :
    let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    let T (x : ℝ) := helfferAlmostAnalytic f χ x y
    let T' (x : ℝ) := helfferAlmostAnalytic (deriv f) χ x y
    ‖∫ x in Icc a b, T x*deformedShiftVarianceContourPrimitive u t (z x) w‖ ≤
      (‖T a‖+‖T b‖+(∫ x in Icc a b, ‖T' x‖))*M := by
  intro z T T'
  let Q (x : ℝ) := deformedShiftVarianceContourLog u t (z x) w
  have hQ : Continuous Q := by
    have hZ (x : ℝ) : (z x).im ≠ 0 := by simpa [z,Complex.mul_im] using hy
    have hC : Continuous z := by unfold z; fun_prop
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hasDerivAt_deformedShiftVarianceContourLog_first hn u ht (hZ x) hw).continuousAt.comp hC.continuousAt
  have hT' : Continuous T' := by
    have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    unfold T' helfferAlmostAnalytic
    have := hf'.continuous
    have := hf'.continuous_deriv_one
    fun_prop
  rw [integral_Icc_helfferAlmostAnalytic_mul_deformedShiftVarianceContourPrimitive hn u ht hf hab hy hw]
  change ‖T a*Q a-T b*Q b+∫ x in Icc a b, T' x*Q x‖ ≤ _
  have hA : ‖T a*Q a‖ ≤ ‖T a‖*M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBound a (left_mem_Icc.mpr hab)) (norm_nonneg _)
  have hB : ‖T b*Q b‖ ≤ ‖T b‖*M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBound b (right_mem_Icc.mpr hab)) (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add hA hB)) (norm_integral_mul_le_sup_right hT' hQ hBound)).trans_eq ?_)
  ring


theorem norm_integral_helfferAlmostAnalytic_mul_deformedShiftVarianceContourPrimitive_sub_weighted_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b y : ℝ} (hab : a ≤ b) (hy : y ≠ 0)
    {w : ℂ} (hw : w.im ≠ 0) :
    let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    let T (x : ℝ) := helfferAlmostAnalytic f χ x y
    let T' (x : ℝ) := helfferAlmostAnalytic (deriv f) χ x y
    ‖(∫ x in Icc a b, T x*deformedShiftVarianceContourPrimitive u t (z x) w)-
      (∫ x in Icc a b, T x*deformedShiftVarianceContourWeightedPrimitive u t (z x) w)‖ ≤
      ‖T a‖+‖T b‖+(∫ x in Icc a b, ‖T' x‖) := by
  intro z T T'
  let P (x : ℝ) := deformedShiftVarianceContourPrimitive u t (z x) w
  let P₁ (x : ℝ) := deformedShiftVarianceContourWeightedPrimitive u t (z x) w
  let B (v : ℂ) := deformedShiftSubordinateProductTrace u t v w
  let V (x : ℝ) := (t:ℂ)*B (z x)
  let V' (x : ℝ) := (t:ℂ)*deriv B (z x)
  let S : Set ℂ := {z | z.im ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun Complex.continuous_im continuous_const
  have hZ (x : ℝ) : z x ∈ S := by simpa [z,S,Complex.mul_im] using hy
  have hZC : Continuous z := by unfold z; fun_prop
  have hBZ : DifferentiableOn ℂ B S :=
    fun z hz => (hasDerivAt_deformedShiftSubordinateProductTrace_first hn u (z':=w) ht hz).differentiableAt.differentiableWithinAt
  have hV : Continuous V := (hBZ.continuousOn.comp_continuous hZC hZ).const_mul _
  have hV' : Continuous V' :=
    ((hBZ.analyticOnNhd hS).deriv.continuousOn.comp_continuous hZC hZ).const_mul _
  have hTC : Continuous T := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_helfferAlmostAnalytic_horizontal hf x y (χ:=χ)).continuousAt
  have hT'C : Continuous T' := by
    have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    unfold T' helfferAlmostAnalytic
    have := hf'.continuous
    have := hf'.continuous_deriv_one
    fun_prop
  have hZ' (x : ℝ) : HasDerivAt z (1:ℂ) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).add_const ((y:ℂ)*Complex.I)
  have hVD (x : ℝ) : HasDerivAt V (V' x) x := by
    have hB := (hasDerivAt_deformedShiftSubordinateProductTrace_first hn u (z':=w) ht (hZ x)).differentiableAt.hasDerivAt
    have h := (hB.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x (hZ' x)
    have h' : HasDerivAt (fun x => B (z x)) (deriv B (z x)) x := by
      simpa only [B,Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul] using h
    exact h'.const_mul _
  let Z (x : ℝ) := (z x,w)
  have hZ'c : Continuous Z := hZC.prodMk continuous_const
  have hPC : Continuous P := (differentiableOn_deformedShiftVarianceContourKernels hn u ht).1.continuousOn.comp_continuous hZ'c (fun x => ⟨hZ x,hw⟩)
  have hP₁C : Continuous P₁ := (differentiableOn_deformedShiftVarianceContourWeightedPrimitive hn u ht).continuousOn.comp_continuous hZ'c (fun x => ⟨hZ x,hw⟩)
  have hI : IntegrableOn (fun x => T x*P x) (Icc a b) :=
    (hTC.mul hPC).continuousOn.integrableOn_compact isCompact_Icc
  have hI₁ : IntegrableOn (fun x => T x*P₁ x) (Icc a b) :=
    (hTC.mul hP₁C).continuousOn.integrableOn_compact isCompact_Icc
  have hQ : (∫ x in Icc a b, T x*P x)-(∫ x in Icc a b, T x*P₁ x) =
      ∫ x in Icc a b, T x*V' x := by
    rw [← integral_sub hI hI₁]
    apply integral_congr_ae
    filter_upwards with x
    have h := deformedShiftVarianceContourWeightedPrimitive_eq_sub u t (z x) w
    change P₁ x=P x-V' x at h
    rw [h]
    ring
  have hFTC := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hTC.continuousOn hV.continuousOn
    (fun x _ => hasDerivAt_helfferAlmostAnalytic_horizontal hf x y (χ:=χ)) (fun x _ => hVD x)
    (hT'C.intervalIntegrable a b) (hV'.intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at hFTC
  change ‖(∫ x in Icc a b, T x*P x)-(∫ x in Icc a b, T x*P₁ x)‖ ≤ _
  rw [hQ,hFTC]
  have hB (x : ℝ) : ‖V x‖ ≤ 1 :=
    (norm_scaled_deformedShiftSubordinateProductTrace_lt_one hn u ht (hZ x) hw).le
  have hA (x : ℝ) : ‖T x*V x‖ ≤ ‖T x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hB x)
  have hC : ‖∫ x in Icc a b, T' x*V x‖ ≤ ∫ x in Icc a b, ‖T' x‖ := by
    simpa only [mul_one] using norm_integral_mul_le_sup_right hT'C hV (fun x _ => hB x)
  have hD := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hA b) (hA a))) hC)
  exact hD.trans_eq (by ring)

end LevyProbe
