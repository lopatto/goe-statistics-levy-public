module

public import Gaussian.DeformedShiftT2InnerFullDifference
public import Gaussian.DeformedShiftT2PhaseAreaHolomorphy
import Mathlib.Tactic.Ring

/-! Exact reduction from the full inner trace to the central joint area. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Function MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The full-inner error and the central kernel error add as two
separate signed contributions, with the original single phase scalar. -/
theorem norm_deformedShiftT2SolvedFullArea_sub_reference_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hFlat : ∀ y ∈ Ioo (-e) e, χ y = 1) (hEven : Function.Even χ)
    {r ε h : ℝ} (hε : 0 < ε)
    (hStable : ∀ z : ℂ, z.re ∈ Icc (-r) r → |z.im| ∈ Icc ε h →
      1-deformedShiftExpectedSchurResponse u t z ≠ 0) (s : ℝ) (reference : ℂ → ℂ → ℂ) :
    let D := deformedShiftVarianceContourCentralRegion r ε h
    let T := uncurry (helfferDbarTwice f χ)
    let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    let c := Complex.I*(s:ℂ)/(2*(Real.pi:ℂ))
    let F := deformedShiftT2SolvedFullArea u t f χ s
    let G := deformedShiftT2OffRealSolved u t f s T D
    let K (z w : ℂ) := (∑ i, deformedShiftComplexDeletionCovariance (gaussianFrom u t) i
      (deformedShiftT2OuterWeight u t f i s z) w/(deformedShiftMeanSchurDenominator u i t z)^2)/
        (1-deformedShiftExpectedSchurResponse u t z)
    ‖(∫ p in D, T p*F (z p))-c*deformedShiftVarianceContourAreaPair f f χ D D reference‖ ≤
      ‖∫ p in D, T p*(F (z p)-c*G (z p))‖+
      ‖c*(deformedShiftVarianceContourAreaPair f f χ D D K-
        deformedShiftVarianceContourAreaPair f f χ D D reference)‖ := by
  intro D T z c F G K
  let U := {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  have hNear (y : ℝ) (hy : |y| < e) : deriv χ y = 0 := by
    have hEq : χ =ᶠ[nhds y] (fun _ => 1) := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo (-e) e, Ioo_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2, hFlat⟩
    exact hEq.deriv_eq.trans (deriv_const y 1)
  have hD : IsCompact D := by
    have hEq : D = deformedShiftVarianceContourStrip (-r) r ε h true ∪
        deformedShiftVarianceContourStrip (-r) r ε h false := by
      ext p
      exact (mem_deformedShiftVarianceContourStrip_union_iff hε p).symm
    rw [hEq]
    exact (isCompact_deformedShiftVarianceContourStrip _ _ _ _ _).union
      (isCompact_deformedShiftVarianceContourStrip _ _ _ _ _)
  have hzC : Continuous z := by unfold z; fun_prop
  have hA : Continuous T := continuous_uncurry_helfferDbarTwice hf hχ
  have hNonreal (p : ℝ × ℝ) (hp : p ∈ D) : p.2 ≠ 0 := abs_pos.mp (hε.trans_le hp.2.1)
  have hzU (p : ℝ × ℝ) (hp : p ∈ D) : z p ∈ U := by
    have hRe : (z p).re = p.1 := by simp [z,Complex.mul_re]
    have hIm : (z p).im = p.2 := by simp [z,Complex.mul_im]
    exact ⟨by rw [hIm]; exact hNonreal p hp,
      hStable (z p) (by rw [hRe]; exact hp.1) (by rw [hIm]; exact hp.2)⟩
  have hDiv : IntegrableOn (fun p => 2*‖T p‖/|p.2|) D :=
    (integrable_helfferDbarTwice_div_abs_height hf hχ hfS hχS he hNear).integrableOn
  have hF : DifferentiableOn ℂ F U :=
    differentiableOn_deformedShiftT2SolvedFullArea u hu ht s hf hχ hfS hχS he hFlat hEven
  have hG : DifferentiableOn ℂ G U :=
    differentiableOn_deformedShiftT2OffRealSolved u hu ht hf.continuous.measurable s
      hA.measurable hD.measurableSet hNonreal hDiv
  have hFI : IntegrableOn (fun p => T p*F (z p)) D :=
    (hA.continuousOn.mul (hF.continuousOn.comp hzC.continuousOn hzU)).integrableOn_compact hD
  have hGI : IntegrableOn (fun p => T p*G (z p)) D :=
    (hA.continuousOn.mul (hG.continuousOn.comp hzC.continuousOn hzU)).integrableOn_compact hD
  have hCentral : (∫ p in D, T p*G (z p)) = deformedShiftVarianceContourAreaPair f f χ D D K := by
    unfold deformedShiftVarianceContourAreaPair
    apply setIntegral_congr_fun hD.measurableSet
    intro p hp
    have hPoint : G (z p) = ∫ q in D, T q*K (z p) (z q) :=
      deformedShiftT2OffRealSolved_helffer_eq_integral_kernel u hu ht hf hχ hfS hχS he hNear s D (hzU p hp).1
    change T p*G (z p) = ∫ q in D, T p*T q*K (z p) (z q)
    rw [hPoint,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    exact (mul_assoc _ _ _).symm
  have hTrim : (∫ p in D, T p*(F (z p)-c*G (z p))) =
      (∫ p in D, T p*F (z p))-c*deformedShiftVarianceContourAreaPair f f χ D D K := by
    simp_rw [mul_sub,show ∀ p : ℝ × ℝ, T p*(c*G (z p)) = c*(T p*G (z p)) from fun p => by ring]
    rw [integral_sub hFI (hGI.const_mul c),integral_const_mul,hCentral]
  rw [hTrim]
  have hSum : (∫ p in D, T p*F (z p))-c*deformedShiftVarianceContourAreaPair f f χ D D reference =
      ((∫ p in D, T p*F (z p))-c*deformedShiftVarianceContourAreaPair f f χ D D K)+
      c*(deformedShiftVarianceContourAreaPair f f χ D D K-
        deformedShiftVarianceContourAreaPair f f χ D D reference) := by ring
  rw [hSum]
  exact norm_add_le _ _

end LevyProbe
