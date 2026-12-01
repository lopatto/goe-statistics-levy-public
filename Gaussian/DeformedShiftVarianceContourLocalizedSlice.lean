module

public import Gaussian.DeformedShiftVarianceContourHorizontalSlices

/-! Full spatial slices reduce to the weighted primitive in the
regularity window, with a controlled exterior contribution. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped Interval

namespace LevyProbe

theorem integral_Icc_split_three_of_continuous {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ x in Icc a d, F x) =
      (∫ x in Icc a b, F x)+(∫ x in Icc b c, F x)+(∫ x in Icc c d, F x) := by
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hbc,← intervalIntegral.integral_of_le hcd,
    ← intervalIntegral.integral_of_le (hab.trans (hbc.trans hcd))]
  rw [intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable a b)
    (hF.intervalIntegrable b c),intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable a c) (hF.intervalIntegrable c d)]

theorem norm_integral_deformedShiftVarianceContourPrimitive_sub_native_bulk_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b y q M : ℝ} (hA : a ≤ -q) (hB : q ≤ b)
    (hq : 0 ≤ q) (hy : y ≠ 0) {w : ℂ} (hw : w.im ≠ 0)
    (hGap : |w.re|+8*Real.sqrt t ≤ q)
    (hfa : f a=0) (hfa' : deriv f a=0) (hfb : f b=0) (hfb' : deriv f b=0)
    (hM : ∀ x ∈ Icc a b, ‖helfferAlmostAnalytic f χ x y‖ ≤ M) :
    let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    let F (x : ℝ) := helfferAlmostAnalytic f χ x y
    let L := ∫ x in Icc a b, ‖helfferAlmostAnalytic (deriv f) χ x y‖
    ‖(∫ x in Icc a b, F x*deformedShiftVarianceContourPrimitive u t (z x) w) -
      (∫ x in Icc (-q) q, F x*deformedShiftVarianceContourWeightedPrimitive u t (z x) w)‖ ≤
      4*M+3*L := by
  intro z F L
  let G (x : ℝ) := helfferAlmostAnalytic (deriv f) χ x y
  let P (x : ℝ) := deformedShiftVarianceContourPrimitive u t (z x) w
  let W (x : ℝ) := deformedShiftVarianceContourWeightedPrimitive u t (z x) w
  have hq' : -q ≤ q := by linarith only [hq]
  have hab : a ≤ b := hA.trans (hq'.trans hB)
  have hFa : F a=0 := by simp [F,helfferAlmostAnalytic,hfa,hfa']
  have hFb : F b=0 := by simp [F,helfferAlmostAnalytic,hfb,hfb']
  have hFc : Continuous F := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_helfferAlmostAnalytic_horizontal hf x y (χ:=χ)).continuousAt
  have hGc : Continuous G := by
    have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have := hf'.continuous
    have := hf'.continuous_deriv_one
    unfold G helfferAlmostAnalytic
    fun_prop
  let S := {v : ℂ | v.im ≠ 0}
  let Z (x : ℝ) := (z x,w)
  have hZ : Continuous Z := by unfold Z z; fun_prop
  have hZ' (x : ℝ) : Z x ∈ S ×ˢ S :=
    ⟨by simpa [Z,z,S,Complex.mul_im] using hy,hw⟩
  have hPc : Continuous P :=
    (differentiableOn_deformedShiftVarianceContourKernels hn u ht).1.continuousOn.comp_continuous hZ hZ'
  have hGInt : IntegrableOn (fun x => ‖G x‖) (Icc a b) :=
    hGc.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hL {c d : ℝ} (hSub : Icc c d ⊆ Icc a b) : (∫ x in Icc c d, ‖G x‖) ≤ L :=
    setIntegral_mono_set hGInt (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ fun _ hx => hSub hx)
  have hF₀ : ‖F (-q)‖ ≤ M := hM (-q) ⟨hA,hq'.trans hB⟩
  have hF₁ : ‖F q‖ ≤ M := hM q ⟨hA.trans hq',hB⟩
  have hLog (x : ℝ) (hx : q ≤ |x|) : ‖deformedShiftVarianceContourLog u t (z x) w‖ ≤ 1 := by
    have hp : 8*Real.sqrt t ≤ |x-w.re| := by
      have hAbs := abs_add_le (x-w.re) w.re
      rw [sub_add_cancel] at hAbs
      linarith only [hx,hAbs,hGap]
    have hd : 0 < |x-w.re| := (by positivity : 0 < 8*Real.sqrt t).trans_le hp
    have hRe : (z x).re=x := by simp [z,Complex.mul_re]
    have hIm : (z x).im ≠ 0 := by simpa [z,Complex.mul_im] using hy
    have h := norm_deformedShiftVarianceContourLog_far_le hn u ht hIm hw (by rwa [hRe])
    rw [hRe] at h
    exact h.trans ((div_le_one hd).mpr (by linarith only [hp,Real.sqrt_nonneg t]))
  have hLeft : ‖∫ x in Icc a (-q), F x*P x‖ ≤ M+L := by
    have h := norm_integral_helfferAlmostAnalytic_mul_deformedShiftVarianceContourPrimitive_le_of_log_bound
      (χ:=χ) hn u ht hf hA hy hw (M:=1)
      (fun x hx => hLog x ((by linarith only [hx.2] : q ≤ -x).trans (neg_le_abs _)))
    change ‖∫ x in Icc a (-q), F x*P x‖ ≤ (‖F a‖+‖F (-q)‖+∫ x in Icc a (-q), ‖G x‖)*1 at h
    rw [hFa,norm_zero,zero_add,mul_one] at h
    exact h.trans (add_le_add hF₀ (hL (fun _ hx => ⟨hx.1,hx.2.trans (hq'.trans hB)⟩)))
  have hRight : ‖∫ x in Icc q b, F x*P x‖ ≤ M+L := by
    have h := norm_integral_helfferAlmostAnalytic_mul_deformedShiftVarianceContourPrimitive_le_of_log_bound
      (χ:=χ) hn u ht hf hB hy hw (M:=1)
      (fun x hx => hLog x (hx.1.trans (le_abs_self _)))
    change ‖∫ x in Icc q b, F x*P x‖ ≤ (‖F q‖+‖F b‖+∫ x in Icc q b, ‖G x‖)*1 at h
    rw [hFb,norm_zero,add_zero,mul_one] at h
    exact h.trans (add_le_add hF₁ (hL (fun _ hx => ⟨(hA.trans hq').trans hx.1,hx.2⟩)))
  have hCore : ‖(∫ x in Icc (-q) q, F x*P x)-(∫ x in Icc (-q) q, F x*W x)‖ ≤ 2*M+L := by
    have h := norm_integral_helfferAlmostAnalytic_mul_deformedShiftVarianceContourPrimitive_sub_weighted_le
      (χ:=χ) hn u ht hf hq' hy hw
    change ‖(∫ x in Icc (-q) q, F x*P x)-(∫ x in Icc (-q) q, F x*W x)‖ ≤
      ‖F (-q)‖+‖F q‖+∫ x in Icc (-q) q, ‖G x‖ at h
    exact h.trans ((add_le_add (add_le_add hF₀ hF₁) (hL (fun _ hx =>
      ⟨hA.trans hx.1,hx.2.trans hB⟩))).trans_eq (by ring))
  change ‖(∫ x in Icc a b, F x*P x)-(∫ x in Icc (-q) q, F x*W x)‖ ≤ _
  rw [integral_Icc_split_three_of_continuous (F:=fun x => F x*P x)
    hA hq' hB (hFc.mul hPc)]
  rw [show (∫ x in Icc a (-q), F x*P x)+(∫ x in Icc (-q) q, F x*P x)+
      (∫ x in Icc q b, F x*P x)-(∫ x in Icc (-q) q, F x*W x) =
    (∫ x in Icc a (-q), F x*P x)+(∫ x in Icc q b, F x*P x)+
      ((∫ x in Icc (-q) q, F x*P x)-(∫ x in Icc (-q) q, F x*W x)) by ring]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hLeft hRight)) hCore)).trans_eq (by dsimp only [L]; ring)

theorem norm_integral_deformedShiftVarianceContourPrimitive_remote_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b y : ℝ} (hab : a ≤ b) (hy : y ≠ 0)
    {w : ℂ} (hw : w.im ≠ 0) (hFar : R ≤ |w.re|) (hTime : Real.sqrt t ≤ R/4)
    (hSpec : ∀ j, |eigenvalue u j| ≤ R/4)
    (hfa : f a=0) (hfa' : deriv f a=0) (hfb : f b=0) (hfb' : deriv f b=0) :
    let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    ‖∫ x in Icc a b, helfferAlmostAnalytic f χ x y*
        deformedShiftVarianceContourPrimitive u t (z x) w‖ ≤
      ∫ x in Icc a b, ‖helfferAlmostAnalytic (deriv f) χ x y‖ := by
  intro z
  have hB (x : ℝ) (hx : x ∈ Icc a b) : ‖deformedShiftVarianceContourLog u t (z x) w‖ ≤ 1 := by
    have hz : (z x).im ≠ 0 := by simpa [z,Complex.mul_im] using hy
    have hP := norm_scaled_deformedShiftSubordinateProductTrace_le_of_right_pole hn u ht
      (by positivity : 0 ≤ 2/R) hz
      (norm_deformedShiftSubordinatePole_remote_le hn u ht hR hw hFar hTime hSpec)
    have hM : Real.sqrt t*(2/R) ≤ 1/2 := by
      rw [← mul_div_assoc,div_le_iff₀ hR]
      linarith only [hTime]
    exact (norm_deformedShiftVarianceContourLog_le_of_scaled_trace_le_half u t _ _ (hP.trans hM)).trans
      ((mul_le_mul_of_nonneg_left (hP.trans hM) (by norm_num)).trans (by norm_num))
  have h := norm_integral_helfferAlmostAnalytic_mul_deformedShiftVarianceContourPrimitive_le_of_log_bound
    (χ:=χ) hn u ht hf hab hy hw (M:=1) hB
  simpa [helfferAlmostAnalytic,hfa,hfa',hfb,hfb'] using h

end LevyProbe
