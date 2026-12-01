module

public import Gaussian.DeformedShiftT2OffRealTrace
public import Gaussian.ShiftHelfferIntegrable
public import Gaussian.DeformedShiftHolomorphicCovariance
public import Gaussian.DeformedShiftVarianceContourRectangleIBP

/-! The rank envelope makes a compact almost-analytic test compatible
with arbitrary restrictions away from the real line. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped Topology

namespace LevyProbe

theorem norm_helfferDbarTwice_div_abs_height_le_majorant
    {f χ : ℝ → ℝ} {e : ℝ} (he : 0 < e)
    (hχ : ∀ y, |y| < e → deriv χ y = 0) (x y : ℝ) :
    ‖helfferDbarTwice f χ x y‖/|y| ≤ helfferDbarTwiceMajorant f χ e x y := by
  have h := norm_helfferDbarTwice_mul_resolvent_le (f:=f) he hχ x x y
  have hNorm : ‖helfferScalarResolvent x x y‖ = |y|⁻¹ := by
    simp [helfferScalarResolvent,Real.norm_eq_abs]
  rw [norm_mul,hNorm,← div_eq_mul_inv] at h
  exact h

theorem integrable_helfferDbarTwice_div_abs_height
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hFlat : ∀ y, |y| < e → deriv χ y = 0) :
    Integrable (fun p : ℝ × ℝ => 2*‖helfferDbarTwice f χ p.1 p.2‖/|p.2|) := by
  have hA : Continuous (uncurry (helfferDbarTwice f χ)) := continuous_uncurry_helfferDbarTwice hf hχ
  have hM : Measurable (fun p : ℝ × ℝ => 2*‖helfferDbarTwice f χ p.1 p.2‖/|p.2|) :=
    (hA.norm.measurable.const_mul 2).div ((continuous_abs.comp continuous_snd).measurable)
  apply ((integrable_helfferDbarTwiceMajorant hf hχ hfs hχs e).const_mul 2).mono' hM.aestronglyMeasurable
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ = 2*(‖helfferDbarTwice f χ p.1 p.2‖/|p.2|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (norm_helfferDbarTwice_div_abs_height_le_majorant he hFlat p.1 p.2) zero_le_two

theorem norm_deformedShiftComplexDeletionCovariance_le_rank_integrable
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} (hW : Integrable W μ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖deformedShiftComplexDeletionCovariance μ i W z‖ ≤
      (4/|z.im|)*(∫ w, ‖W w‖ ∂μ) := by
  let D := deformedShiftDeletionTrace i z
  have hMean : ‖∫ w, D w ∂μ‖ ≤ 2/|z.im| :=
    (norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ (norm_deformedShiftDeletionTrace_le i hz))
      ).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  have hB (w : UpperEntries n) : ‖D w-(∫ v, D v ∂μ)‖ ≤ 4/|z.im| :=
    (norm_sub_le _ _).trans ((add_le_add (norm_deformedShiftDeletionTrace_le i hz w) hMean).trans_eq (by ring))
  unfold deformedShiftComplexDeletionCovariance
  refine (norm_integral_le_of_norm_le (hW.norm.const_mul (4/|z.im|)) (ae_of_all _ fun w => ?_)).trans_eq ?_
  · rw [norm_mul,mul_comm (4/|z.im|)]
    exact mul_le_mul_of_nonneg_left (hB w) (norm_nonneg _)
  · rw [integral_const_mul]

theorem integrableOn_helfferDbarTwice_mul_deletionCovariance
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {W : UpperEntries n → ℂ} (hW : Measurable W) (hWI : Integrable W μ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hFlat : ∀ y, |y| < e → deriv χ y = 0)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hN : ∀ p ∈ S, p.2 ≠ 0) :
    IntegrableOn (fun p : ℝ × ℝ => helfferDbarTwice f χ p.1 p.2*
      deformedShiftComplexDeletionCovariance μ i W ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) S := by
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let F := deformedShiftComplexDeletionCovariance μ i W
  let M := 2*(∫ w, ‖W w‖ ∂μ)
  let A := uncurry (helfferDbarTwice f χ)
  let D := {p : ℝ × ℝ | p.2 ≠ 0}
  have hZ : Continuous z := by unfold z; fun_prop
  have hZi (p : ℝ × ℝ) : (z p).im = p.2 := by simp [z,Complex.mul_im]
  have hA : Continuous A := continuous_uncurry_helfferDbarTwice hf hχ
  have hF := differentiableOn_deformedShiftComplexDeletionCovariance_of_integrable_weight i hW hWI
  have hC : ContinuousOn (fun p => A p*F (z p)) D :=
    hA.continuousOn.mul (hF.continuousOn.comp hZ.continuousOn (fun p hp => by
      change (z p).im ≠ 0
      rwa [hZi]))
  have hS' : S ⊆ D := fun p hp => hN p hp
  have hAS : AEStronglyMeasurable (fun p => A p*F (z p)) (volume.restrict S) :=
    (hC.mono hS').aestronglyMeasurable hS
  apply ((integrable_helfferDbarTwice_div_abs_height hf hχ hfs hχs he hFlat).const_mul M).integrableOn.mono' hAS
  filter_upwards [ae_restrict_mem hS] with p hp
  change ‖A p*F (z p)‖ ≤ M*(2*‖A p‖/|p.2|)
  rw [norm_mul]
  have hP := norm_deformedShiftComplexDeletionCovariance_le_rank_integrable i hWI
    (z:=z p) (by rw [hZi]; exact hN p hp)
  rw [hZi] at hP
  exact (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans_eq (by unfold M; ring)

end LevyProbe
