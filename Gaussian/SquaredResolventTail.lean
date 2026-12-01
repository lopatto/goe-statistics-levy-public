module

public import Gaussian.AffineSpectralMeasure
public import Gaussian.SpectralMeasurePoissonMass
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Control of squared resolvent tails by the imaginary transform at the cutoff height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

theorem norm_spectralCauchyKernel_sq_le_im_height_of_radius_le {w : ℂ} (hw : 0 < w.im)
    {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : r ≤ |x-w.re|) :
    ‖spectralCauchyKernel w x‖^2 ≤ (2/r)*(spectralCauchyKernel ⟨w.re,r⟩ x).im := by
  let z : ℂ := ⟨w.re,r⟩
  let A := ‖(x : ℂ)-w‖^2
  let B := ‖(x : ℂ)-z‖^2
  have hA : 0 < A := sq_pos_of_pos (hw.trans_le (le_norm_pole_sub_of_im_pos hw x))
  have hB : 0 < B := sq_pos_of_pos (hr.trans_le (le_norm_pole_sub_of_im_pos (z := z) hr x))
  have hA' : A = (x-w.re)^2+w.im^2 := by
    unfold A
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_mul_neg,pow_two]
  have hB' : B = (x-w.re)^2+r^2 := by
    unfold B
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [z,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_sub,neg_mul_neg,pow_two]
  have hSq := (sq_le_sq₀ hr.le (abs_nonneg _)).mpr hx
  have hControl : B ≤ 2*A := by
    rw [sq_abs] at hSq
    linarith only [hSq,hA',hB',sq_nonneg w.im]
  rw [spectralCauchyKernel_im,show ‖spectralCauchyKernel w x‖^2 = A⁻¹ by
    rw [spectralCauchyKernel,norm_inv,inv_pow]]
  change A⁻¹ ≤ (2/r)*(r/B)
  calc
    _ ≤ 2/B := by rw [← one_div,div_le_div_iff₀ hA hB,one_mul]; exact hControl
    _ = _ := by field_simp [hr.ne']

/-- Only the Stieltjes imaginary part at the geometric cutoff enters the
weighted squared-resolvent tail. The bound survives internal height zero. -/
theorem norm_integral_weighted_affineSpectralKernel_sq_outside_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ᵐ x ∂μ, |speed x| ≤ D) (a : ℝ)
    {w : ℂ} (hw : 0 < w.im) {r : ℝ} (hr : 0 < r) :
    let φ := affineSpectralPosition base speed a
    let I := φ ⁻¹' Icc (w.re-r) (w.re+r)
    ‖∫ x in Iᶜ, (speed x:ℂ)*(affineSpectralKernel base speed a w x)^2 ∂μ‖ ≤
      (2*D/r)*(spectralMeasureStieltjes (μ.map φ) ⟨w.re,r⟩).im := by
  intro φ I
  let z : ℂ := ⟨w.re,r⟩
  let f := affineSpectralKernel base speed a w
  let g := affineSpectralKernel base speed a z
  let C := 2*D/r
  have hMeas : MeasurableSet I := measurable_affineSpectralPosition hBase hSpeed a measurableSet_Icc
  have hF : Integrable (fun x => (speed x:ℂ)*(f x)^2) μ := by
    simpa only [f,pow_two] using integrable_affineSpectralKernel_weighted_product μ hBase hSpeed hD a a hw hw
  have hg : Integrable (fun x => C*(g x).im) μ :=
    (Complex.imCLM.integrable_comp (integrable_affineSpectralKernel μ hBase hSpeed a hr)).const_mul C
  have hDom : ∀ᵐ x ∂(μ.restrict Iᶜ), ‖(speed x:ℂ)*(f x)^2‖ ≤ C*(g x).im := by
    filter_upwards [(hD.filter_mono ae_restrict_le),ae_restrict_mem hMeas.compl] with x hx hx'
    have hDist : r ≤ |φ x-w.re| := by
      by_contra! he
      apply hx'
      change φ x ∈ Icc (w.re-r) (w.re+r)
      rcases abs_lt.mp he with ⟨h₁,h₂⟩
      exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    have hKernel : ‖f x‖^2 ≤ (2/r)*(g x).im :=
      norm_spectralCauchyKernel_sq_le_im_height_of_radius_le hw hr hDist
    calc
      _ ≤ D*((2/r)*(g x).im) :=
        mul_le_mul hx hKernel (sq_nonneg _) hD₀
      _ = C*(g x).im := by unfold C; ring
  have hI : (∫ x, C*(g x).im ∂μ) =
      C*(spectralMeasureStieltjes (μ.map φ) z).im := by
    rw [integral_const_mul,spectralMeasureStieltjes_map_affine μ hBase hSpeed a hr]
    congr 1
    exact integral_im (integrable_affineSpectralKernel μ hBase hSpeed a hr)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hF.norm.integrableOn
    hg.integrableOn hDom).trans ?_)
  rw [← hI]
  apply setIntegral_le_integral hg (ae_of_all _ fun x => ?_)
  exact mul_nonneg (by unfold C; positivity)
    (im_spectralCauchyKernel_nonneg (w := z) hr.le (φ x))

/-- An upper bound on the weighted numerator and a real stability margin
give an explicit bound on the label derivative of the center drift. -/
theorem abs_re_affineCenterDerivative_le {v D b K₀ L₀ t : ℝ} {K L : ℂ}
    (hV : |v| ≤ D) (hK : ‖K‖ ≤ K₀) (hL : ‖L‖ ≤ L₀) (hb : 0 < b)
    (hStab : b ≤ ((1 : ℂ)-(t : ℂ)*K).re) :
    |((((v : ℂ)*K-L)/(1-(t : ℂ)*K)).re)| ≤ (D*K₀+L₀)/b := by
  have hDen : b ≤ ‖(1 : ℂ)-(t : ℂ)*K‖ := hStab.trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div]
  have hNum : ‖(v : ℂ)*K-L‖ ≤ D*K₀+L₀ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hL)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hV hK (norm_nonneg _) ((abs_nonneg _).trans hV)
  exact (div_le_div_of_nonneg_right hNum (hb.trans_le hDen).le).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans hNum) hb hDen)

end LevyProbe
