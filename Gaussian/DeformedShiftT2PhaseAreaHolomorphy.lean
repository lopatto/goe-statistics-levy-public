module

public import Gaussian.DeformedShiftT2PhaseFullArea
public import Gaussian.DeformedShiftT1SolvedBound
import Gaussian.DiagonalResolventComplex
import Gaussian.GOEConditioning

/-! The T2 phase error is analytic in the actual outer resolvent
argument even though its inner Helffer–Sjöstrand contour meets the axis. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace LevyProbe

/-- The full inner integral is exactly the original deleted statistic
under its actual square-integrable outer Schur weight. -/
theorem deformedShiftT2FullInner_eq_delete_statistic
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0) (s : ℝ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) :
    let μ := gaussianFrom u t
    deformedShiftT2FullInner u t f χ i s z = Complex.ofReal (2*Real.pi)*
      ∫ w, deformedShiftT2OuterWeight u t f i s z w*
        (deformedShiftDeletionStatistic μ f i w : ℂ) ∂μ := by
  intro μ
  have h := (integral_minorPhase_mul_centeredSchur_mul_deletionStatistic_eq_helffer u hu i ht hz
    s hf hχ hfS hχS he hflat heven).2
  change (∫ w, deformedShiftT2OuterWeight u t f i s z w*
      (deformedShiftDeletionStatistic μ f i w : ℂ) ∂μ) =
    (Complex.ofReal (2*Real.pi))⁻¹*deformedShiftT2FullInner u t f χ i s z at h
  rw [h,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)),one_mul]

/-- The exact inner integral is holomorphic in the outer parameter.
A single deletion-statistic weight suffices to differentiate it. -/
theorem differentiableOn_deformedShiftT2FullInner
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) :
    DifferentiableOn ℂ (deformedShiftT2FullInner u t f χ i s) {z : ℂ | z.im ≠ 0} := by
  let μ := gaussianFrom u t
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let Z := {z : ℂ | z.im ≠ 0}
  let T (w : UpperEntries n) := zeroSites w {i}
  let _ : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_zeroSites {i}).aemeasurable).2 inferInstance
  let a := deformedShiftMeanSchurDenominator u i t
  let A (z : ℂ) (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
  let P := deformedShiftMinorPhase μ f i s
  let Δ := deformedShiftDeletionStatistic μ f i
  let W (w : UpperEntries n) := P w*(Δ w : ℂ)
  have hP := measurable_deformedShiftMinorPhase μ hf.continuous.measurable i s
  have hΔ := measurable_deformedShiftDeletionStatistic μ hf.continuous.measurable i
  have hW : Measurable W := hP.mul (Complex.continuous_ofReal.measurable.comp hΔ)
  obtain ⟨B,hB⟩ := hfS.exists_bound_of_continuous hf.continuous
  have hB' (x : ℝ) : |f x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB' 0)
  have hBound (w : UpperEntries n) : ‖W w‖ ≤ 4*(n : ℝ)*B := by
    unfold W
    rw [norm_mul,norm_deformedShiftMinorPhase,one_mul,Complex.norm_real,Real.norm_eq_abs]
    change |centeredShiftSpectralStatistic μ f w-centeredShiftSpectralStatistic (μ.map T) f (T w)| ≤ _
    exact (abs_sub _ _).trans ((add_le_add
      (abs_centeredShiftSpectralStatistic_le_of_bounded (μ := μ) hB' w)
      (abs_centeredShiftSpectralStatistic_le_of_bounded (μ := μ.map T) hB' (T w))).trans_eq (by ring))
  have hW₂ : MemLp W 2 μ := (memLp_const (4*(n : ℝ)*B)).of_le hW.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact hBound w)
  have hWa : DifferentiableOn ℂ (fun z => ∫ w, W w*A z w ∂μ) Z :=
    fun z hz => (hasDerivAt_integral_mul_deformedShiftSchurDenominator u i t hW hW₂ hz).differentiableAt.differentiableWithinAt
  have ha : DifferentiableOn ℂ a Z := differentiableOn_deformedShiftMeanSchurDenominator u hu i ht
  refine ((hWa.sub (ha.mul_const (∫ w, W w ∂μ))).const_mul (Complex.ofReal (2*Real.pi))).congr ?_
  intro z hz
  rw [deformedShiftT2FullInner_eq_delete_statistic u hu i ht hz s hf hχ hfS hχS he hflat heven]
  let U (w : UpperEntries n) := deformedShiftT2OuterWeight u t f i s z w*(Δ w : ℂ)
  change Complex.ofReal (2*Real.pi)*(∫ w, U w ∂μ) =
    Complex.ofReal (2*Real.pi)*((∫ w, W w*A z w ∂μ)-a z*(∫ w, W w ∂μ))
  congr 1
  have eq (w : UpperEntries n) : U w = W w*A z w-a z*W w := by
    unfold U W deformedShiftT2OuterWeight A a
    ring
  have hA : Integrable (A z) μ :=
    (memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz (by decide : 0 < (2:ℕ))).integrable (by norm_num)
  have hWA : Integrable (fun w => W w*A z w) μ :=
    hA.bdd_mul hW.aestronglyMeasurable (ae_of_all _ hBound)
  simp_rw [eq]
  rw [integral_sub hWA ((hW₂.integrable (by norm_num)).const_mul _),integral_const_mul]

/-- The solved full-area insertion is holomorphic throughout the stable
outer half-planes. -/
theorem differentiableOn_deformedShiftT2SolvedFullArea
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfS : HasCompactSupport f) (hχS : HasCompactSupport χ)
    {e : ℝ} (he : 0 < e) (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) :
    DifferentiableOn ℂ (deformedShiftT2SolvedFullArea u t f χ s)
      {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0} := by
  let T := {z : ℂ | z.im ≠ 0}
  let S := {z : ℂ | z.im ≠ 0 ∧ 1-deformedShiftExpectedSchurResponse u t z ≠ 0}
  have hST : S ⊆ T := fun _ hz => hz.1
  have hQ := (differentiableOn_deformedShiftExpectedSchurResponse u hu ht).mono hST
  have hQ' : DifferentiableOn ℂ (fun z => 1-deformedShiftExpectedSchurResponse u t z) S :=
    (differentiableOn_const _).sub hQ
  have h (i : Fin n) : DifferentiableOn ℂ (fun z => deformedShiftT2FullInner u t f χ i s z/
      (deformedShiftMeanSchurDenominator u i t z)^2) S := by
    have hA (z : ℂ) (hz : z ∈ S) : deformedShiftMeanSchurDenominator u i t z ≠ 0 :=
      norm_pos_iff.mp ((abs_pos.mpr hz.1).trans_le (abs_im_le_norm_deformedShiftMeanSchurDenominator u i t hz.1))
    exact ((differentiableOn_deformedShiftT2FullInner u hu i ht s hf hχ hfS hχS he hflat heven).mono hST).div
      (((differentiableOn_deformedShiftMeanSchurDenominator u hu i ht).mono hST).pow _) (fun z hz => pow_ne_zero _ (hA z hz))
  have hSum := DifferentiableOn.fun_sum (s := S) (u := Finset.univ) (fun i _ => h i)
  exact (hSum.div hQ' (fun z (hz : z ∈ S) => hz.2)).const_mul _

end LevyProbe
