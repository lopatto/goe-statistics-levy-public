module

public import Gaussian.DeformedShiftWeightedDeletionHelffer
public import Gaussian.DeformedShiftDeletionCovarianceL2
public import Gaussian.ShiftSquareNormalizedTilt
public import Gaussian.ShiftHelfferThreeStrips

/-! The variance estimate for the original phase's quadratic Taylor
remainder uses the same holomorphic contour with a square-normalized tilt. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval ComplexConjugate

namespace LevyProbe

/-- A bounded real test has a bounded centered spectral statistic. -/
theorem abs_centeredShiftSpectralStatistic_le_of_bounded
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (w : UpperEntries n) :
    |centeredShiftSpectralStatistic μ f w| ≤ 2*(n : ℝ)*B := by
  have hP (x : UpperEntries n) : ‖shiftSpectralStatistic f x‖ ≤ (n : ℝ)*B := by
    rw [Real.norm_eq_abs]
    exact abs_shiftSpectralStatistic_le hB x
  have hE : |∫ x, shiftSpectralStatistic f x ∂μ| ≤ (n : ℝ)*B := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const ((n : ℝ)*B)) (ae_of_all _ hP)).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  unfold centeredShiftSpectralStatistic
  exact (abs_sub _ _).trans ((add_le_add (abs_shiftSpectralStatistic_le hB w) hE).trans_eq (by ring))

/-- The true centered deletion of a compact smooth test is a uniformly
bounded real statistic under the actual measure. -/
theorem exists_abs_deformedShiftDeletionStatistic_le
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {f : ℝ → ℝ} (hf : Continuous f) (hfS : HasCompactSupport f) :
    ∃ M ≥ 0, ∀ w, |deformedShiftDeletionStatistic μ f i w| ≤ M := by
  let P (w : UpperEntries n) := zeroSites w {i}
  have hP : Measurable P := measurable_zeroSites {i}
  let _ : IsProbabilityMeasure (μ.map P) :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  obtain ⟨B,hB⟩ := hf.bounded_above_of_compact_support hfS
  have hAbs (x : ℝ) : |f x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
  have hB₀ : 0 ≤ B := (abs_nonneg (f 0)).trans (hAbs 0)
  let M₀ := 4*(n : ℝ)*B
  refine ⟨M₀,by unfold M₀; positivity,fun w => ?_⟩
  unfold deformedShiftDeletionStatistic
  refine (abs_sub _ _).trans ((add_le_add
    (abs_centeredShiftSpectralStatistic_le_of_bounded (μ := μ) hAbs w)
    (abs_centeredShiftSpectralStatistic_le_of_bounded (μ := μ.map P) hAbs (P w))).trans_eq ?_)
  unfold M₀
  ring

/-- In a probability law the expected absolute deletion is at most its
square mean, with the integrability justified by compactness of the test. -/
theorem integral_abs_deformedShiftDeletionStatistic_le_sqrt_integral_sq
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {f : ℝ → ℝ} (hf : Continuous f) (hfS : HasCompactSupport f) :
    (∫ w, |deformedShiftDeletionStatistic μ f i w| ∂μ) ≤
      Real.sqrt (∫ w, (deformedShiftDeletionStatistic μ f i w)^2 ∂μ) := by
  let S := deformedShiftDeletionStatistic μ f i
  obtain ⟨M,hM,hSM⟩ := exists_abs_deformedShiftDeletionStatistic_le (μ := μ) i hf hfS
  have hSm : Measurable S := measurable_deformedShiftDeletionStatistic μ hf.measurable i
  have hS : MemLp S 2 μ := (memLp_const M).of_le hSm.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg hM,Real.norm_eq_abs]; exact hSM w)
  have h₂ : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_norm_le_Lp_mul_Lq h₂
    (show MemLp S (ENNReal.ofReal (2 : ℝ)) μ by simpa using hS)
    (show MemLp (fun _ : UpperEntries n => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ from memLp_const _)
  simpa only [Real.norm_eq_abs,abs_one,one_pow,mul_one,sq_abs,Real.rpow_two,Real.one_rpow,
    integral_const,probReal_univ,one_smul,one_div,Real.sqrt_eq_rpow] using h

/-- The exact squared mean needed in the quadratic phase remainder follows
from the same Ward variance envelopes and source height decomposition. -/
theorem sqrt_integral_sq_deformedShiftDeletionStatistic_le_of_contours
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ] (i : Fin n)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {a b c d r q h H e : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hr : 0 < r) (hrq : r ≤ q) (hqh : q ≤ h) (hhH : h ≤ H) (hhe : h < e)
    (hfSupp : tsupport f ⊆ Icc a b) (hχSupp : tsupport χ ⊆ Icc (-H) H)
    (hfa : deriv f a = 0) (hfb : deriv f b = 0)
    (hfc : deriv f c = 0) (hfd : deriv f d = 0)
    (hχ₁ : ∀ y ∈ Ioo (-e) e, χ y = 1) (heven : ∀ y, χ (-y) = χ y)
    (hχrange : ∀ y, |χ y| ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ z : ℂ, z.re ∈ Icc a b → |z.im| ∈ Icc r H →
      (z.re ∈ Icc c d ∨ h ≤ |z.im|) →
      (∫ w, ‖deformedShiftDeletionTrace i z w-
        (∫ v, deformedShiftDeletionTrace i z v ∂μ)‖^2 ∂μ) ≤ C/|z.im|^3) :
    let L₂ := ∫ x, |deriv (deriv f) x|
    let U := (∫ x in c..d, |deriv (deriv f) x|)*(2*Real.sqrt C*Real.sqrt q) +
      (∫ x in c..d, |deriv f x|)*(4*Real.sqrt C/Real.sqrt q) +
      ((∫ x in a..c, |deriv (deriv f) x|)+(∫ x in d..b, |deriv (deriv f) x|))*(4*(h-r)) +
      (∫ x in a..b, |deriv f x|)*(4*Real.sqrt C/Real.sqrt h) +
      (∫ x in a..b, |f x|)*(∫ y in h..H, |deriv χ y| * Real.sqrt (C/y^3))
    Real.sqrt (∫ w, (deformedShiftDeletionStatistic μ f i w)^2 ∂μ) ≤ (8*r*L₂+2*U)/(2*Real.pi) := by
  intro L₂ U
  let S := deformedShiftDeletionStatistic μ f i
  let σ := Real.sqrt (∫ w, (S w)^2 ∂μ)
  obtain ⟨M₀,hM₀,hS⟩ := exists_abs_deformedShiftDeletionStatistic_le (μ := μ) i hf.continuous hfS
  have hSm : Measurable S := measurable_deformedShiftDeletionStatistic μ hf.continuous.measurable i
  obtain ⟨W,M,hM,hW,hWb,hW₂,hExact⟩ := exists_real_squareNormalizedTilt (μ := μ) hSm
    hM₀ hS
  let K := deformedShiftComplexDeletionCovariance μ i W
  let F (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2*K ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
  have hWLp : MemLp W 2 μ := (memLp_const M).of_le hW.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg hM]; exact (hWb w).2)
  have hI := integral_helfferDbarTwice_mul_deformedShiftComplexDeletionCovariance (μ := μ) i hW hM
    (fun w => (hWb w).2) hf hχ hfS hχS (hr.trans (hrq.trans_lt (hqh.trans_lt hhe))) hχ₁ heven
  have hNorm : ‖∫ p, F p‖ = (2*Real.pi)*σ := by
    rw [hI.2,hExact,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hK : DifferentiableOn ℂ K {z : ℂ | z.im ≠ 0} :=
    differentiableOn_deformedShiftComplexDeletionCovariance i hW hM (fun w => (hWb w).2)
  have hRank (z : ℂ) (hz : z.im ≠ 0) : ‖K z‖ ≤ 4/|z.im| :=
    norm_deformedShiftComplexDeletionCovariance_le_rank_of_squareNormalized i hWLp hW₂ hz
  have hBound (z : ℂ) (hx : z.re ∈ Icc a b) (hy : |z.im| ∈ Icc r H)
      (hzD : z.re ∈ Icc c d ∨ h ≤ |z.im|) : ‖K z‖ ≤ Real.sqrt (C/|z.im|^3) := by
    exact (norm_deformedShiftComplexDeletionCovariance_le_sqrt_of_squareNormalized i hWLp hW₂
      (abs_pos.mp (hr.trans_le hy.1))).trans (Real.sqrt_le_sqrt (hVar z hx hy hzD))
  have h := norm_integral_helfferDbarTwice_mul_three_strips_le hf hχ hfS hac hcd hdb hr hrq hqh hhH hhe
    hfSupp hχSupp hfa hfb hfc hfd hχ₁ heven hχrange hK
    (fun z hz => deformedShiftComplexDeletionCovariance_conj μ i (fun w => (hWb w).1) hz)
    hI.1 hC (by norm_num : (0 : ℝ) ≤ 4) hRank hBound
  apply (le_div_iff₀ Real.two_pi_pos).2
  change σ*(2*Real.pi) ≤ _
  rw [mul_comm σ,← hNorm]
  convert h using 1
  unfold U L₂
  ring

end LevyProbe
