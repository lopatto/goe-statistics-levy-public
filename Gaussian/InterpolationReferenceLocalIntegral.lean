module

public import Gaussian.InterpolationReferenceTransport
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The physical change of variables for the continuous central part of the reference law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- On an atom-free physical window the label law restricts to exactly
(1/N) times Lebesgue measure on its central label preimage. -/
theorem restrict_interpolationBaseLabelMeasure_preimage
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo ≤ hi)
    {q : ℝ → ℝ} (hq : Measurable q) {J : Set ℝ} (hJ : MeasurableSet J)
    (hLo : q lo ∉ J) (hHi : q hi ∉ J)
    (hOuter : ∀ i : Fin n, i ∉ Icc lo hi → q i ∉ J) :
    (interpolationBaseLabelMeasure p lo hi).restrict (q ⁻¹' J) =
      (n : ℝ≥0∞)⁻¹ • volume.restrict (q ⁻¹' J ∩ Ico (lo : ℝ) (hi : ℝ)) := by
  classical
  let T := q ⁻¹' J
  have hT : MeasurableSet T := hq hJ
  have hOutside : ((∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (i : ℝ)) : Measure ℝ).restrict T = 0 := by
    rw [← Measure.restrictₗ_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i hi'
    rw [Measure.restrictₗ_apply,restrict_dirac,
      ite_eq_right (show (i : ℝ) ∉ T from hOuter i (by simpa using hi'))]
  unfold interpolationBaseLabelMeasure
  rw [interpolationReferenceMeasure_eq_mapped_labels_add_atoms hp₀ hp₁ h measurable_id]
  change (_ : Measure ℝ).restrict T = _
  simp only [Measure.map_id,id_eq,Measure.restrict_smul,Measure.restrict_add,
    Measure.restrict_restrict hT,restrict_dirac,
    ite_eq_right (show (lo : ℝ) ∉ T from hLo),ite_eq_right (show (hi : ℝ) ∉ T from hHi),
    smul_zero,add_zero,hOutside,T]

/-- The actual central density is the inverse label derivative divided by
the matrix size, including when the transported integrand has a label weight. -/
theorem integral_interpolationBaseLabelMeasure_preimage_eq
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo ≤ hi)
    {q : ℝ → ℝ} (hq : Measurable q) {J : Set ℝ} (hJ : MeasurableSet J)
    (hLo : q lo ∉ J) (hHi : q hi ∉ J)
    (hOuter : ∀ i : Fin n, i ∉ Icc lo hi → q i ∉ J)
    {ψ dψ : ℝ → ℝ} (hImage : ψ '' J = q ⁻¹' J ∩ Ico (lo : ℝ) (hi : ℝ))
    (hInv : ∀ E ∈ J, q (ψ E) = E)
    (hMono : MonotoneOn ψ J) (hD : ∀ E ∈ J, HasDerivWithinAt ψ (dψ E) J E)
    (weight integrand : ℝ → ℂ) :
    (∫ x in q ⁻¹' J, weight x*integrand (q x) ∂(interpolationBaseLabelMeasure p lo hi)) =
      (n : ℝ)⁻¹ • ∫ E in J, dψ E • (weight (ψ E)*integrand E) := by
  rw [restrict_interpolationBaseLabelMeasure_preimage hp₀ hp₁ h hq hJ hLo hHi hOuter,
    integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,← hImage,
    integral_image_eq_integral_deriv_smul_of_monotoneOn hJ hD hMono]
  congr 1
  apply setIntegral_congr_fun hJ
  intro E hE
  simp only [hInv E hE]

end LevyProbe
