module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! Conversion of CDF discrepancies into smooth-test discrepancies in BEYY v3. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A test represented by an integral of its derivative to infinity
can be averaged by integrating that derivative against the CDF. -/
theorem integral_eq_neg_integral_cdf_mul_of_tail
    {μ : Measure ℝ} [IsFiniteMeasure μ] {g D : ℝ → ℂ}
    (hD : Integrable D) (hTail : ∀ x, g x = -(∫ t in Ici x, D t)) :
    Integrable (fun t => (μ.real (Iic t) : ℂ) * D t) ∧
      (∫ x, g x ∂μ) = -(∫ t, (μ.real (Iic t) : ℂ) * D t) := by
  let S : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let F := S.indicator (fun p : ℝ × ℝ => D p.2)
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have hFI : Integrable F (μ.prod volume) := (hD.comp_snd μ).indicator hS
  have hLeft (x : ℝ) : (∫ t, F (x,t)) = ∫ t in Ici x, D t := by
    change (∫ t, (Ici x).indicator D t) = _
    rw [integral_indicator measurableSet_Ici]
  have hRight (t : ℝ) : (∫ x, F (x,t) ∂μ) = (μ.real (Iic t) : ℂ) * D t := by
    change (∫ x, (Iic t).indicator (fun _ => D t) x ∂μ) = _
    rw [integral_indicator measurableSet_Iic, setIntegral_const, Complex.real_smul]
  refine ⟨by simpa only [hRight] using hFI.integral_prod_right, ?_⟩
  simp_rw [hTail, integral_neg, ← hLeft]
  have hF' : Integrable (Function.uncurry (fun x t => F (x,t))) (μ.prod volume) := hFI
  rw [integral_integral_swap (μ := μ) (ν := volume) hF']
  simp_rw [hRight]

/-- A pointwise bound on the CDF difference can depend on the energy.
In particular the improved bound need only hold on the support of the
test derivative. -/
theorem norm_integral_sub_le_of_cdf_discrepancy
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g D : ℝ → ℂ}
    (hD : Integrable D) (hTail : ∀ x, g x = -(∫ t in Ici x, D t))
    {K : ℝ → ℝ} (hK : ∀ t, |μ.real (Iic t) - ν.real (Iic t)| ≤ K t)
    (hI : Integrable (fun t => K t * ‖D t‖)) :
    ‖(∫ x, g x ∂μ) - (∫ x, g x ∂ν)‖ ≤ ∫ t, K t * ‖D t‖ := by
  have hμ := integral_eq_neg_integral_cdf_mul_of_tail (μ := μ) hD hTail
  have hν := integral_eq_neg_integral_cdf_mul_of_tail (μ := ν) hD hTail
  have hEq : (∫ x, g x ∂μ) - (∫ x, g x ∂ν) =
      -(∫ t, ((μ.real (Iic t) - ν.real (Iic t) : ℝ) : ℂ) * D t) := by
    rw [hμ.2, hν.2]
    simp_rw [Complex.ofReal_sub, sub_mul, integral_sub hμ.1 hν.1]
    ring
  rw [hEq, norm_neg]
  exact norm_integral_le_of_norm_le hI (ae_of_all _ fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _))

/-- A uniform CDF discrepancy bounds the test error by the \(L^1\) norm of the
test derivative. -/
theorem norm_integral_sub_le_of_uniform_cdf_discrepancy
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g D : ℝ → ℂ}
    (hD : Integrable D) (hTail : ∀ x, g x = -(∫ t in Ici x, D t))
    {K : ℝ} (hK : ∀ t, |μ.real (Iic t) - ν.real (Iic t)| ≤ K) :
    ‖(∫ x, g x ∂μ) - (∫ x, g x ∂ν)‖ ≤ K * ∫ t, ‖D t‖ := by
  rw [← integral_const_mul]
  exact norm_integral_sub_le_of_cdf_discrepancy hD hTail hK (hD.norm.const_mul K)

end LevyProbe
