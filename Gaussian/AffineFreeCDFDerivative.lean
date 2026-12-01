module

public import Gaussian.AffineLogArgumentDerivative
public import Gaussian.AffineSpectralDerivative
public import Gaussian.SpectralMeasureStability

/-! The logarithmic cumulative derivative along a physical affine branch. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The free cumulative primitive of an affine reference at a physical
value (m), with the normalization on the full left half-line. -/
def affineFreeCDFAt {X : Type*} [MeasurableSpace X] (μ : Measure X) (base speed : X → ℝ)
    (t a : ℝ) (z m : ℂ) : ℝ :=
  1-((∫ x, affineLogArgument base speed a (z+(t : ℂ)*m) x ∂μ)+
    ((t : ℂ)*m^2/2).im)/Real.pi

/-- At fixed variance time, the cumulative derivative contains the
external energy derivative and the Poisson-weighted affine pole derivative. -/
theorem hasDerivWithinAt_affineFreeCDFAt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD : ∀ᵐ x ∂μ, |speed x| ≤ D)
    {s : Set ℝ} {a t : ℝ} (ha : a ∈ s) {z m : ℝ → ℂ} {z' : ℂ}
    (hZ : HasDerivWithinAt z z' s a) (hM : ContinuousWithinAt m s a)
    (ht : 0 < t) (hExternal : 0 ≤ (z a).im) (hPos : 0 < (z a+(t : ℂ)*m a).im)
    (hFixed : ∀ b ∈ s, m b =
      spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed b)) (z b+(t : ℂ)*m b)) :
    let f := affineSpectralKernel base speed a (z a+(t : ℂ)*m a)
    HasDerivWithinAt (fun b => affineFreeCDFAt μ base speed t b (z b) (m b))
      ((z'*m a-(∫ x, (speed x:ℂ)*f x ∂μ)).im/Real.pi) s a := by
  intro f
  let w := fun b => z b+(t : ℂ)*m b
  let ν := μ.map (affineSpectralPosition base speed a)
  have hφ := measurable_affineSpectralPosition hBase hSpeed a
  let _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hDen := subordination_denominator_ne_zero ν hExternal ht hPos rfl (hFixed a ha)
  have hK : (∫ x, (spectralCauchyKernel (w a) x)^2 ∂ν) = ∫ x, (f x)^2 ∂μ :=
    integral_map hφ.aemeasurable
      ((continuous_spectralCauchyKernel hPos).pow 2).aestronglyMeasurable
  change (1 : ℂ)-(t : ℂ)*(∫ x, (spectralCauchyKernel (w a) x)^2 ∂ν) ≠ 0 at hDen
  rw [hK] at hDen
  have hDm := hasDerivWithinAt_stieltjes_of_affine_subordination μ hBase hSpeed hD
    ha hZ hM hPos hFixed hDen
  let K := ∫ x, (f x)^2 ∂μ
  let L := ∫ x, (speed x:ℂ)*(f x)^2 ∂μ
  let u := (z'*K-L)/(1-(t : ℂ)*K)
  change HasDerivWithinAt m u s a at hDm
  let w' := z'+(t : ℂ)*u
  have hDw : HasDerivWithinAt w w' s a := hZ.add (hDm.const_mul _)
  have hLog := hasDerivWithinAt_integral_affineLogArgument μ hBase hSpeed hD
    (w := w) (s := s) (a := a) (w' := w') hPos hDw
  have hF : Integrable f μ := integrable_affineSpectralKernel μ hBase hSpeed a hPos
  have hSp : Integrable (fun x => (speed x:ℂ)*f x) μ := by
    refine Integrable.of_bound ((Complex.continuous_ofReal.measurable.comp hSpeed).mul
      (measurable_affineSpectralKernel hBase hSpeed a hPos)).aestronglyMeasurable
      (D*(w a).im⁻¹) (hD.mono fun x hx => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hx (norm_affineSpectralKernel_le base speed a hPos x)
      (norm_nonneg _) ((abs_nonneg _).trans hx)
  have hIntegrable : Integrable (fun x => ((speed x:ℂ)-w')*f x) μ := by
    rw [show (fun x => ((speed x:ℂ)-w')*f x) =
      (fun x => (speed x:ℂ)*f x)-(fun x => w'*f x) from by
        funext x
        exact sub_mul _ _ _]
    exact hSp.sub (hF.const_mul w')
  have hSto : (∫ x, f x ∂μ) = m a := by
    rw [hFixed a ha,spectralMeasureStieltjes_map_affine μ hBase hSpeed a hPos]
  have hSwap : (∫ x, (((speed x : ℂ)-w')*f x).im ∂μ) =
      ((∫ x, (speed x:ℂ)*f x ∂μ)-w'*m a).im := by
    have hi := integral_im hIntegrable
    change (∫ x, (((speed x : ℂ)-w')*f x).im ∂μ) =
      (∫ x, ((speed x:ℂ)-w')*f x ∂μ).im at hi
    simp_rw [sub_mul] at hi
    rw [integral_sub hSp (hF.const_mul w'),integral_const_mul,hSto] at hi
    simpa only [sub_mul] using hi
  change HasDerivWithinAt (fun b => ∫ x, affineLogArgument base speed b (w b) x ∂μ)
    (∫ x, (((speed x : ℂ)-w')*f x).im ∂μ) s a at hLog
  rw [hSwap] at hLog
  have hQuad := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt a
    (((hDm.pow 2).const_mul (t : ℂ)).div_const 2)
  have hFinal := ((hLog.add hQuad).div_const Real.pi).const_sub (1 : ℝ)
  have hCoeff : -(((∫ x, (speed x:ℂ)*f x ∂μ)-w'*m a).im +
      ((t : ℂ)*((2 : ℂ)*(m a)^(2-1)*u)/2).im)/Real.pi =
      (z'*m a-(∫ x, (speed x:ℂ)*f x ∂μ)).im/Real.pi := by
    rw [← Complex.add_im,← Complex.neg_im]
    congr 2
    unfold w'
    ring
  convert hFinal using 1
  · rfl
  simpa only [Complex.imCLM_apply, Nat.cast_ofNat,neg_div] using hCoeff.symm

end LevyProbe
