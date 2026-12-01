module

public import Gaussian.DeformedShiftT2InnerRegionSplit
public import Gaussian.DeformedShiftT2CentralRectangle
import Gaussian.GOEConditioning

/-! The central outer integral inherits the exact inner region
decomposition with its original characteristic scalar. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped BigOperators

namespace LevyProbe

theorem deformedShiftT2OffRealSolved_eq_integral_kernel
    {n : ℕ} {u : UpperEntries n} {t : ℝ} {f : ℝ → ℝ} {s : ℝ}
    {A : ℝ × ℝ → ℂ} {D : Set (ℝ × ℝ)} {z : ℂ}
    (hI : ∀ i : Fin n, IntegrableOn (fun p : ℝ × ℝ => A p*
      deformedShiftComplexDeletionCovariance (gaussianFrom u t) i
        (deformedShiftT2OuterWeight u t f i s z) ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) D) :
    let K (w : ℂ) := (∑ i, deformedShiftComplexDeletionCovariance (gaussianFrom u t) i
      (deformedShiftT2OuterWeight u t f i s z) w/(deformedShiftMeanSchurDenominator u i t z)^2)/
        (1-deformedShiftExpectedSchurResponse u t z)
    deformedShiftT2OffRealSolved u t f s A D z =
      ∫ p in D, A p*K ((p.1:ℂ)+(p.2:ℂ)*Complex.I) := by
  intro K
  let Q := 1-deformedShiftExpectedSchurResponse u t z
  let B (i : Fin n) := deformedShiftMeanSchurDenominator u i t z
  let C (i : Fin n) (p : ℝ × ℝ) := deformedShiftComplexDeletionCovariance
    (gaussianFrom u t) i (deformedShiftT2OuterWeight u t f i s z) ((p.1:ℂ)+(p.2:ℂ)*Complex.I)
  change (∑ i, (∫ p in D, A p*C i p)/(B i)^2)/Q =
    ∫ p in D, A p*((∑ i, C i p/(B i)^2)/Q)
  calc
    _ = (∑ i, ∫ p in D, A p*C i p/(B i)^2)/Q := by simp_rw [integral_div]
    _ = (∫ p in D, ∑ i, A p*C i p/(B i)^2)/Q := by
      rw [integral_finsetSum _ (fun i _ => (hI i).div_const _)]
    _ = ∫ p in D, (∑ i, A p*C i p/(B i)^2)/Q := by rw [integral_div]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [← mul_div_assoc,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => mul_div_assoc _ _ _)

theorem deformedShiftT2OffRealSolved_helffer_eq_integral_kernel
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hFlat : ∀ y, |y| < e → deriv χ y = 0)
    (s : ℝ) (D : Set (ℝ × ℝ)) {z : ℂ} (hz : z.im ≠ 0) :
    let A := uncurry (helfferDbarTwice f χ)
    let K (w : ℂ) := (∑ i, deformedShiftComplexDeletionCovariance (gaussianFrom u t) i
      (deformedShiftT2OuterWeight u t f i s z) w/(deformedShiftMeanSchurDenominator u i t z)^2)/
        (1-deformedShiftExpectedSchurResponse u t z)
    deformedShiftT2OffRealSolved u t f s A D z =
      ∫ p in D, A p*K ((p.1:ℂ)+(p.2:ℂ)*Complex.I) := by
  intro A K
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  apply deformedShiftT2OffRealSolved_eq_integral_kernel
  intro i
  obtain ⟨hW,hW₂⟩ := measurable_memLp_deformedShiftT2OuterWeight u hu ht hf.continuous.measurable i s hz
  exact (integrable_helfferDbarTwice_mul_deletionCovariance i hW (hW₂.integrable (by norm_num))
    hf hχ hfs hχs he hFlat).integrableOn

set_option maxHeartbeats 800000 in
theorem integral_deformedShiftT2SolvedFullArea_sub_central_eq_near_add_outgoing
    {n : ℕ} (u : UpperEntries n) (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 ≤ t) {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hFlat : ∀ y, |y| < e → deriv χ y = 0)
    {q ε h : ℝ} (hε : 0 < ε) (hFlatNear : ∀ y, |y| ≤ ε → χ y=1 ∧ deriv χ y=0)
    (hStab : ∀ z : ℂ, z.re ∈ Icc (-q) q → |z.im| ∈ Icc ε h →
      1-deformedShiftExpectedSchurResponse u t z ≠ 0) (s : ℝ) :
    let A := uncurry (helfferDbarTwice f χ)
    let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
    let D := deformedShiftVarianceContourCentralRegion q ε h
    let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    let c := ((s:ℂ)*Complex.I/(Complex.ofReal (2*Real.pi)))
    let F₁ := deformedShiftT2NearAxisSolved u t f χ ε s
    let F₂ := deformedShiftT2OffRealSolved u t f s A (S \ D)
    (∫ p in D, A p*(deformedShiftT2SolvedFullArea u t f χ s (z p)-
        c*deformedShiftT2OffRealSolved u t f s A D (z p))) =
      c*(∫ p in D, A p*F₁ (z p))+c*(∫ p in D, A p*F₂ (z p)) := by
  intro A S D z c F₁ F₂
  let U := {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  have hA : Continuous A := continuous_uncurry_helfferDbarTwice hf hχ
  have hS : MeasurableSet S := measurableSet_le measurable_const (continuous_abs.comp continuous_snd).measurable
  have hU : D = deformedShiftVarianceContourStrip (-q) q ε h true ∪
      deformedShiftVarianceContourStrip (-q) q ε h false := by
    ext p
    exact (mem_deformedShiftVarianceContourStrip_union_iff hε p).symm
  have hD : IsCompact D := by
    rw [hU]
    exact (isCompact_deformedShiftVarianceContourStrip _ _ _ _ _).union
      (isCompact_deformedShiftVarianceContourStrip _ _ _ _ _)
  have hNz (p : ℝ × ℝ) (hp : p ∈ S \ D) : p.2 ≠ 0 := abs_pos.mp (hε.trans_le hp.1)
  have hE : IntegrableOn (fun p => 2*‖A p‖/|p.2|) (S \ D) :=
    (integrable_helfferDbarTwice_div_abs_height hf hχ hfs hχs he hFlat).integrableOn
  have hD₂c : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp hf).2.2.continuous_deriv_one
  have hD₂ : Integrable (deriv (deriv f)) := hD₂c.integrable_of_hasCompactSupport hfs.deriv.deriv
  have hF₁ : DifferentiableOn ℂ F₁ U :=
    differentiableOn_deformedShiftT2NearAxisSolved u hu ht hf.continuous.measurable
      hD₂c.measurable hD₂ hε.le hFlatNear s
  have hF₂ : DifferentiableOn ℂ F₂ U :=
    differentiableOn_deformedShiftT2OffRealSolved u hu ht hf.continuous.measurable s
      hA.measurable (hS.diff hD.measurableSet) hNz hE
  have hzC : Continuous z := by unfold z; fun_prop
  have hzN (p : ℝ × ℝ) (hp : p ∈ D) : z p ∈ U := by
    have hRe : (z p).re=p.1 := by simp [z,Complex.mul_re]
    have hIm : (z p).im=p.2 := by simp [z,Complex.mul_im]
    exact ⟨by rw [hIm]; exact abs_pos.mp (hε.trans_le hp.2.1),
      hStab (z p) (by rw [hRe]; exact hp.1) (by rw [hIm]; exact hp.2)⟩
  have hFI {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
      IntegrableOn (fun p => A p*F (z p)) D :=
    (hA.continuousOn.mul (hF.continuousOn.comp hzC.continuousOn hzN)).integrableOn_compact hD
  calc
    _ = ∫ p in D, c*(A p*F₁ (z p)+A p*F₂ (z p)) := by
      apply setIntegral_congr_fun hD.measurableSet
      intro p hp
      have hPoint := deformedShiftT2SolvedFullArea_sub_central_eq_near_add_outgoing
        u hu ht hf hχ hfs hχs he hFlat q ε h s (z:=z p) (hzN p hp).1
      change deformedShiftT2SolvedFullArea u t f χ s (z p)-
        c*deformedShiftT2OffRealSolved u t f s A D (z p) = c*(F₁ (z p)+F₂ (z p)) at hPoint
      change A p*(deformedShiftT2SolvedFullArea u t f χ s (z p)-
        c*deformedShiftT2OffRealSolved u t f s A D (z p)) = _
      rw [hPoint]
      ring
    _ = _ := by
      rw [integral_const_mul,integral_add (hFI hF₁) (hFI hF₂),mul_add]

end LevyProbe
