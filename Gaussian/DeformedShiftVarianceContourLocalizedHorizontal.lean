module

public import Gaussian.DeformedShiftVarianceContourLocalizedSlice

/-! The full compact-test lower horizontals reduce to the native bulk
square under its original separation and polynomial spectral cap. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped Interval

namespace LevyProbe

private theorem integrableOn_mul_setIntegral_continuous {a b c d : ℝ}
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {K : ℝ × ℝ → ℂ} (hK : Continuous K) :
    IntegrableOn (fun y => g y*(∫ x in Icc a b, f x*K (x,y))) (Icc c d) := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν := (volume : Measure ℝ).restrict (Icc c d)
  let F (p : ℝ × ℝ) := g p.2*(f p.1*K p)
  have hF : Continuous F := (hg.comp continuous_snd).mul ((hf.comp continuous_fst).mul hK)
  have hI : Integrable F (μ.prod ν) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hY : Integrable (fun y => ∫ x, g y*(f x*K (x,y)) ∂μ) ν :=
    MeasureTheory.Integrable.integral_prod_right hI
  apply hY.congr
  filter_upwards with y
  exact integral_const_mul (g y) (fun x => f x*K (x,y))

private theorem integral_Icc_split_three_of_integrable {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) {F : ℝ → ℂ}
    (hF : IntegrableOn F (Icc a d)) :
    (∫ x in Icc a d, F x) =
      (∫ x in Icc a b, F x)+(∫ x in Icc b c, F x)+(∫ x in Icc c d, F x) := by
  have hI₁ : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hF.mono_set (fun _ hx => ⟨hx.1,hx.2.trans (hbc.trans hcd)⟩))
  have hI₂ : IntervalIntegrable F volume b c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr
      (hF.mono_set (fun _ hx => ⟨hab.trans hx.1,hx.2.trans hcd⟩))
  have hI₃ : IntervalIntegrable F volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hF.mono_set (fun _ hx => ⟨(hab.trans hbc).trans hx.1,hx.2⟩))
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hbc,← intervalIntegral.integral_of_le hcd,
    ← intervalIntegral.integral_of_le (hab.trans (hbc.trans hcd))]
  rw [intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂,
    intervalIntegral.integral_add_adjacent_intervals (hI₁.trans hI₂) hI₃]

theorem norm_deformedShiftVarianceContour_full_horizontal_sub_native_bulk_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {g : ℝ → ℂ} (hg : Continuous g)
    {a b η ζ q S M : ℝ} (hA : a ≤ -q) (hB : q ≤ b) (hq : 0 ≤ q) (hqR : q < R)
    (hη : η ≠ 0) (hζ : ζ ≠ 0) (hTime : Real.sqrt t ≤ R/4) (hGap : S+8*Real.sqrt t ≤ q)
    (hSpec : ∀ j, |eigenvalue u j| ≤ R/4)
    (hfa : f a=0) (hfa' : deriv f a=0) (hfb : f b=0) (hfb' : deriv f b=0)
    (hSupp : ∀ y ∈ Icc a b, g y ≠ 0 → |y| ≤ S ∨ R ≤ |y|)
    (hM : ∀ x ∈ Icc a b, ‖helfferAlmostAnalytic f χ x η‖ ≤ M) :
    let z (x : ℝ) := (x:ℂ)+(η:ℂ)*Complex.I
    let w (x : ℝ) := (x:ℂ)+(ζ:ℂ)*Complex.I
    let F (x : ℝ) := helfferAlmostAnalytic f χ x η
    let L := ∫ x in Icc a b, ‖helfferAlmostAnalytic (deriv f) χ x η‖
    ‖(∫ y in Icc a b, ∫ x in Icc a b, F x*g y*deformedShiftVarianceContourPrimitive u t (z x) (w y))-
      (∫ y in Icc (-q) q, ∫ x in Icc (-q) q,
        F x*g y*deformedShiftVarianceContourWeightedPrimitive u t (z x) (w y))‖ ≤
      (4*M+5*L)*(∫ y in Icc a b, ‖g y‖) := by
  intro z w F L
  let T := Icc a b
  let Q := Icc (-q) q
  let K₀ (p : ℝ × ℝ) := deformedShiftVarianceContourPrimitive u t (z p.1) (w p.2)
  let K₁ (p : ℝ × ℝ) := deformedShiftVarianceContourWeightedPrimitive u t (z p.1) (w p.2)
  let X (y : ℝ) := g y*(∫ x in T, F x*K₀ (x,y))
  let Y (y : ℝ) := g y*(∫ x in Q, F x*K₁ (x,y))
  have hq' : -q ≤ q := by linarith only [hq]
  have hab : a ≤ b := hA.trans (hq'.trans hB)
  have hQ : Q ⊆ T := fun _ hx => ⟨hA.trans hx.1,hx.2.trans hB⟩
  have hQT₀ : Icc a (-q) ⊆ T := fun _ hx => ⟨hx.1,hx.2.trans (hq'.trans hB)⟩
  have hQT₁ : Icc q b ⊆ T := fun _ hx => ⟨hA.trans (hq'.trans hx.1),hx.2⟩
  have hF : Continuous F := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_helfferAlmostAnalytic_horizontal hf x η (χ:=χ)).continuousAt
  let S' := {z : ℂ | z.im ≠ 0}
  let Z (p : ℝ × ℝ) := (z p.1,w p.2)
  have hZC : Continuous Z := by unfold Z z w; fun_prop
  have hZn (x : ℝ) : (z x).im ≠ 0 := by simpa [z,Complex.mul_im] using hη
  have hWn (y : ℝ) : (w y).im ≠ 0 := by simpa [w,Complex.mul_im] using hζ
  have hWr (y : ℝ) : (w y).re=y := by simp [w,Complex.mul_re]
  have hMap (p : ℝ × ℝ) : Z p ∈ S' ×ˢ S' := ⟨hZn _,hWn _⟩
  have hK₀ : Continuous K₀ :=
    (differentiableOn_deformedShiftVarianceContourKernels hn u ht).1.continuousOn.comp_continuous
      hZC hMap
  have hK₁ : Continuous K₁ :=
    (differentiableOn_deformedShiftVarianceContourWeightedPrimitive hn u ht).continuousOn.comp_continuous
      hZC hMap
  have hXI : IntegrableOn X T := integrableOn_mul_setIntegral_continuous hF hg hK₀
  have hYI : IntegrableOn Y Q := integrableOn_mul_setIntegral_continuous hF hg hK₁
  have hG : IntegrableOn (fun y => ‖g y‖) T := hg.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hLocal (y : ℝ) (hy : y ∈ Q) : ‖X y-Y y‖ ≤ (4*M+3*L)*‖g y‖ := by
    by_cases hz : g y=0
    · simp [X,Y,hz]
    have hy' : |y| ≤ q := abs_le.mpr hy
    have hSupp' : |y| ≤ S := (hSupp y (hQ hy) hz).resolve_right (not_le.mpr (hy'.trans_lt hqR))
    have hG' : |(w y).re|+8*Real.sqrt t ≤ q := by
      rw [hWr]
      linarith only [hSupp',hGap]
    have h := norm_integral_deformedShiftVarianceContourPrimitive_sub_native_bulk_le (χ:=χ) hn u ht
      hf hA hB hq hη (hWn y) hG' hfa hfa' hfb hfb' hM
    change ‖(∫ x in T, F x*K₀ (x,y))-(∫ x in Q, F x*K₁ (x,y))‖ ≤ 4*M+3*L at h
    unfold X Y
    rw [← mul_sub,norm_mul,mul_comm (4*M+3*L)]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hRemote (y : ℝ) (hy : y ∈ T) (hyLarge : q ≤ |y|) : ‖X y‖ ≤ L*‖g y‖ := by
    by_cases hz : g y=0
    · simp [X,hz]
    have hFar : R ≤ |y| := (hSupp y hy hz).resolve_left
      (by intro h; linarith only [hyLarge,h,hGap,Real.sqrt_pos.mpr ht])
    have h := norm_integral_deformedShiftVarianceContourPrimitive_remote_le
      (χ:=χ) hn u ht hR hf hab hη (hWn y) (by rwa [hWr]) hTime hSpec hfa hfa' hfb hfb'
    change ‖∫ x in T, F x*K₀ (x,y)‖ ≤ L at h
    unfold X
    rw [norm_mul,mul_comm L]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hLen : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr hab))
  have hBound {U : Set ℝ} (hUS : U ⊆ T) (hU : MeasurableSet U) {Z : ℝ → ℂ}
      (hZ : IntegrableOn Z U) {C : ℝ} (hC : 0 ≤ C)
      (hPoint : ∀ y ∈ U, ‖Z y‖ ≤ C*‖g y‖) :
      ‖∫ y in U, Z y‖ ≤ C*(∫ y in T, ‖g y‖) := by
    calc
      _ ≤ ∫ y in U, ‖Z y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in U, C*‖g y‖ := setIntegral_mono_on hZ.norm
        ((hG.mono_set hUS).const_mul C) hU hPoint
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hG (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hx => hUS hx)) hC
  have hEnd₀ := hBound hQT₀ measurableSet_Icc (hXI.mono_set hQT₀) hLen (fun y hy =>
    hRemote y (hQT₀ hy) ((by linarith only [hy.2] : q ≤ -y).trans (neg_le_abs _)))
  have hEnd₁ := hBound hQT₁ measurableSet_Icc (hXI.mono_set hQT₁) hLen (fun y hy =>
    hRemote y (hQT₁ hy) (hy.1.trans (le_abs_self _)))
  have hD : IntegrableOn (fun y => X y-Y y) Q := (hXI.mono_set hQ).sub hYI
  have hMid := hBound hQ measurableSet_Icc hD (by positivity : 0 ≤ 4*M+3*L) hLocal
  have hPair (W : Set ℝ) (K : ℝ × ℝ → ℂ) (y : ℝ) :
      (∫ x in W, F x*g y*K (x,y)) = g y*(∫ x in W, F x*K (x,y)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  change ‖(∫ y in T, ∫ x in T, F x*g y*K₀ (x,y))-
    (∫ y in Q, ∫ x in Q, F x*g y*K₁ (x,y))‖ ≤ _
  simp_rw [hPair]
  change ‖(∫ y in T, X y)-(∫ y in Q, Y y)‖ ≤ _
  rw [integral_Icc_split_three_of_integrable hA hq' hB hXI]
  have hEq : (∫ y in Icc a (-q), X y)+(∫ y in Q, X y)+(∫ y in Icc q b, X y)-
      (∫ y in Q, Y y) =
    (∫ y in Icc a (-q), X y)+(∫ y in Icc q b, X y)+(∫ y in Q, X y-Y y) := by
    rw [integral_sub (hXI.mono_set hQ) hYI]
    ring
  rw [hEq]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hEnd₀ hEnd₁)) hMid)).trans_eq (by ring)

end LevyProbe
