module

public import Gaussian.AffineSpectralDerivative
public import Gaussian.SpectralMeasureStability
import Mathlib.Analysis.Calculus.MeanValue

/-! Spatial derivative of the physical Stieltjes transform at fixed external height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The physical transform at fixed height, including the real boundary,
has the squared-resolvent derivative divided by its stability factor. -/
theorem hasDerivWithinAt_spectralMeasure_fixed_height
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {J : Set ℝ} {E t η : ℝ}
    (hE : E ∈ J) (ht : 0 < t) (hη : 0 ≤ η) {m : ℝ → ℂ}
    (hC : ContinuousWithinAt m J E)
    (hM : ∀ x ∈ J, m x =
      spectralMeasureStieltjes μ ((x : ℂ)+(η : ℂ)*Complex.I+(t : ℂ)*m x))
    (hY : 0 < ((E : ℂ)+(η : ℂ)*Complex.I+(t : ℂ)*m E).im) :
    let w := (E : ℂ)+(η : ℂ)*Complex.I+(t : ℂ)*m E
    let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
    HasDerivWithinAt m (K/(1-(t : ℂ)*K)) J E := by
  intro w K
  let z := fun x : ℝ => (x : ℂ)+(η : ℂ)*Complex.I
  have hZ₀ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt E (hasDerivAt_id E)
  have hZ : HasDerivWithinAt z (1 : ℂ) J E := by
    simpa only [z,Function.comp_def,id_eq,Complex.ofRealCLM_apply,Complex.ofReal_one] using
      (hZ₀.add_const ((η : ℂ)*Complex.I)).hasDerivWithinAt (s := J)
  have hZpos : 0 ≤ (z E).im := by
    simpa only [z,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add]
      using hη
  have hDen : (1 : ℂ)-(t : ℂ)*K ≠ 0 := subordination_denominator_ne_zero μ hZpos ht hY rfl
    (hM E hE)
  have he (x : ℝ) : affineSpectralPosition id (fun _ : ℝ => (0 : ℝ)) x = id := by
    funext y
    simp [affineSpectralPosition]
  have hFixed : ∀ x ∈ J, m x = spectralMeasureStieltjes
      (μ.map (affineSpectralPosition id (fun _ : ℝ => 0) x)) (z x+(t : ℂ)*m x) := by
    intro x hx
    simpa only [he,Measure.map_id] using hM x hx
  have hf (q : ℂ) : affineSpectralKernel id (fun _ : ℝ => 0) E q = spectralCauchyKernel q := by
    funext x
    simp only [affineSpectralKernel,he,id_eq]
  have h := hasDerivWithinAt_stieltjes_of_affine_subordination μ
    (base := id) (speed := fun _ : ℝ => 0) measurable_id measurable_const
    (D := 0) (ae_of_all _ fun _ => by simp) hE hZ hC hY hFixed
    (by simpa only [hf,K,w,z] using hDen)
  simpa only [hf,K,w,z,Complex.ofReal_zero,zero_mul,integral_zero,sub_zero,one_mul] using h

/-- An initial squared-resolvent estimate and a stability margin give a
uniform fixed-height spectral Lipschitz bound. -/
theorem norm_spectralMeasure_fixed_height_sub_le_of_stability
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {lo hi E₁ E₂ t η B b : ℝ}
    (hE₁ : E₁ ∈ Icc lo hi) (hE₂ : E₂ ∈ Icc lo hi)
    (ht : 0 < t) (hη : 0 ≤ η) (hb : 0 < b) {m : ℝ → ℂ}
    (hC : ContinuousOn m (Icc lo hi))
    (hM : ∀ x ∈ Icc lo hi, m x =
      spectralMeasureStieltjes μ ((x : ℂ)+(η : ℂ)*Complex.I+(t : ℂ)*m x))
    (hY : ∀ x ∈ Icc lo hi, 0 < ((x : ℂ)+(η : ℂ)*Complex.I+(t : ℂ)*m x).im)
    (hB : ∀ x ∈ Icc lo hi,
      let K := ∫ a, (spectralCauchyKernel ((x : ℂ)+(η : ℂ)*Complex.I+(t : ℂ)*m x) a)^2 ∂μ
      ‖K‖ ≤ B ∧ b ≤ ((1 : ℂ)-(t : ℂ)*K).re) :
    ‖m E₂-m E₁‖ ≤ (B/b)*|E₂-E₁| := by
  let K := fun x : ℝ => ∫ a, (spectralCauchyKernel ((x : ℂ)+(η : ℂ)*Complex.I+(t : ℂ)*m x) a)^2 ∂μ
  have hD (x : ℝ) (hx : x ∈ Icc lo hi) :
      HasDerivWithinAt m (K x/(1-(t : ℂ)*K x)) (Icc lo hi) x :=
    hasDerivWithinAt_spectralMeasure_fixed_height μ hx ht hη (hC x hx) hM (hY x hx)
  have hBound (x : ℝ) (hx : x ∈ Icc lo hi) : ‖K x/(1-(t : ℂ)*K x)‖ ≤ B/b := by
    rw [norm_div]
    have hDen : b ≤ ‖(1 : ℂ)-(t : ℂ)*K x‖ := (hB x hx).2.trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    exact (div_le_div_of_nonneg_right (hB x hx).1 (hb.trans_le hDen).le).trans
      (div_le_div_of_nonneg_left ((norm_nonneg _).trans (hB x hx).1) hb hDen)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hBound (convex_Icc lo hi)
    hE₁ hE₂
  simpa only [Real.norm_eq_abs] using h

end LevyProbe
