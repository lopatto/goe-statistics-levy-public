module

public import Gaussian.CentralLabelDensityProfile
public import Gaussian.InterpolationReferenceLocalIntegral

/-! The inverse-label profile is the density of the actual continuous reference. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A weighted central integral of the normalized label law has exactly
the inverse-label density on the atom-free physical window. -/
theorem integral_interpolationBaseLabelMeasure_eq_inverseDensity
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo ≤ hi)
    {ψ transport : ℝ → ℝ} (hQ : Measurable transport)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hSame : EqOn transport ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hD : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x)
    (hPos : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), 0 < deriv ψ x)
    {J : Set ℝ} (hJ : MeasurableSet J) (hWindow : J ⊆ Ioo (ψ lo) (ψ hi))
    (hOuter : ∀ i : Fin n, i ∉ Icc lo hi → transport i ∉ J)
    (weight integrand : ℝ → ℂ) :
    let hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h
    let q := classicalSpectralLocation (clampedCentralLabel (lo : ℝ) (hi : ℝ) hℝ ψ)
    let ρ := inverseTransportDensity (n : ℝ)⁻¹ (deriv ψ) q
    (∫ x in transport ⁻¹' J, weight x*integrand (transport x) ∂(interpolationBaseLabelMeasure p lo hi)) =
      ∫ E in J, (ρ E : ℂ)*(weight (q E)*integrand E) := by
  intro hℝ q ρ
  have hLo : transport lo ∉ J := by
    intro he
    have hl := hSame (show (lo : ℝ) ∈ Icc (lo : ℝ) (hi : ℝ) from ⟨le_rfl,hℝ⟩)
    exact (lt_irrefl (ψ lo)) (hl ▸ (hWindow he).1)
  have hHi : transport hi ∉ J := by
    intro he
    have hh := hSame (show (hi : ℝ) ∈ Icc (lo : ℝ) (hi : ℝ) from ⟨hℝ,le_rfl⟩)
    exact (lt_irrefl (ψ hi)) (hh ▸ (hWindow he).2)
  have hImage := image_inverseCentralLabel_eq_preimage hℝ hC hS hSame hWindow
  have hInv (E : ℝ) (he : E ∈ J) : transport (q E) = E := by
    have hq := inverseCentralLabel_mem_and_eq hℝ hC hS (hWindow he)
    exact (hSame (Ioo_subset_Icc_self hq.1)).trans hq.2
  have hMono : MonotoneOn q J := (monotoneOn_inverseCentralLabel hℝ hC hS).mono hWindow
  have hDq (E : ℝ) (he : E ∈ J) : HasDerivWithinAt q (deriv ψ (q E))⁻¹ J E :=
    (hasDerivAt_inverseCentralLabel hℝ hC hS (hWindow he) hD hPos).hasDerivWithinAt
  rw [integral_interpolationBaseLabelMeasure_preimage_eq hp₀ hp₁ h hQ hJ hLo hHi hOuter
    hImage hInv hMono hDq,← integral_smul]
  apply setIntegral_congr_fun hJ
  intro E _
  simp only [ρ,q,inverseTransportDensity,div_eq_mul_inv,RCLike.real_smul_eq_coe_mul,Complex.ofReal_mul,mul_assoc]
  rfl

end LevyProbe
