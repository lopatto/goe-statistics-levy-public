module

public import Gaussian.AffineSpectralCenterRatePath

/-! A fixed-rank scalar slope has no singularity from the vanishing clock. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The mass-preserving center displacement averages the label velocity
against the positive Poisson kernel. Uniform weighted second poles and
characteristic stability then bound the exact real center-rate derivative. -/
theorem abs_affineSpectralCenterRateSlope_le_of_weighted_poles
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {a t E D P R b : ℝ} {m : ℂ} (hm : 0 < m.im)
    (hD : 0 ≤ D) (hWeight : ∀ᵐ x ∂μ, |speed x| ≤ D) (hb : 0 < b) :
    let w := (E:ℂ)+(t:ℂ)*m
    let f := affineSpectralKernel base speed a w
    let K := ∫ x, (f x)^2 ∂μ
    0 < w.im → (∫ x, f x ∂μ) = m →
    ‖K‖ ≤ P → ‖∫ x, (speed x:ℂ)*(f x)^2 ∂μ‖ ≤ R →
    b ≤ ((1:ℂ)-(t:ℂ)*K).re →
    |affineSpectralCenterRateSlope μ base speed a t E m| ≤ (D*P+R)/b := by
  intro w f K hw hFixed hK hR hStable
  let A := ∫ x, (speed x:ℂ)*f x ∂μ
  let u := A.im/m.im
  let R' := ∫ x, (speed x:ℂ)*(f x)^2 ∂μ
  let S := (1:ℂ)-(t:ℂ)*K
  have hImBound : |A.im| ≤ D*m.im := by
    have h := abs_im_integral_weighted_affineSpectralKernel_le μ hBase hSpeed hWeight a hw
    rwa [spectralMeasureStieltjes_map_affine μ hBase hSpeed a hw,hFixed] at h
  have hu : |u| ≤ D := by
    unfold u
    rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]
    exact hImBound
  have hS : b ≤ ‖S‖ := hStable.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hPN : 0 ≤ P := (norm_nonneg K).trans hK
  have hRN : 0 ≤ R := (norm_nonneg R').trans hR
  change |((((u:ℂ)*K-R')/S)).re| ≤ (D*P+R)/b
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div]
  have hNumerator := (norm_sub_le ((u:ℂ)*K) R').trans
    (add_le_add (show ‖(u:ℂ)*K‖ ≤ D*P by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul hu hK (norm_nonneg _) hD) hR)
  exact (div_le_div_of_nonneg_right hNumerator (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) hb hS)

end LevyProbe
