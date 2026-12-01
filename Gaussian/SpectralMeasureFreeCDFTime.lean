module

public import Gaussian.SpectralMeasureFreeCDF
public import Gaussian.SpectralMeasureTimeDerivative

/-! Burgers transport of the free cumulative for a general starting law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- Along a physical characteristic the complex logarithmic cumulative
derivative has its exact variance-time flux. -/
theorem hasDerivWithinAt_spectralMeasureFreeCDFAt_time
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : Set ℝ} {a : ℝ}
    (ha : a ∈ s) (ha₀ : 0 < a) {z m : ℝ → ℂ} {z' : ℂ}
    (hZ : HasDerivWithinAt z z' s a) (hM : ContinuousWithinAt m s a)
    (hExternal : 0 ≤ (z a).im) (hHeight : 0 < (z a+(a : ℂ)*m a).im)
    (hFixed : ∀ b ∈ s, m b = spectralMeasureStieltjes μ (z b+(b : ℂ)*m b)) :
    HasDerivWithinAt (fun b => spectralMeasureFreeCDFAt μ b (z b) (m b))
      ((z'*m a+(m a)^2/2).im/Real.pi) s a := by
  let w := fun b : ℝ => z b+(b : ℂ)*m b
  let f := spectralCauchyKernel (w a)
  let K := ∫ x, (f x)^2 ∂μ
  let u := ((z'+m a)*K)/(1-(a : ℂ)*K)
  have hDm : HasDerivWithinAt m u s a :=
    hasDerivWithinAt_freeSpectralMeasure_time μ ha ha₀ hZ hM hExternal hHeight hFixed
  have hT : HasDerivWithinAt (fun b : ℝ => (b:ℂ)) (1 : ℂ) s a := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)
    simpa only [Function.comp_def,id_eq,Complex.ofRealCLM_apply,Complex.ofReal_one] using
      h.hasDerivWithinAt (s := s)
  let w' := z'+(m a+(a : ℂ)*u)
  have hwD : HasDerivWithinAt w w' s a := by
    have h := hZ.add (hT.mul hDm)
    have hFun : z+(fun b : ℝ => (b : ℂ))*m = w := by funext b; rfl
    rw [hFun] at h
    simpa only [w',one_mul] using h
  have hArg := hasDerivWithinAt_integral_affineLogArgument μ (base := id)
    (speed := fun _ : ℝ => (0 : ℝ)) measurable_id measurable_const
    (D := 0) (ae_of_all _ fun _ => by simp) (w := w) (s := s) (a := a) (w' := w')
    hHeight hwD
  have hId (b : ℝ) : affineSpectralPosition id (fun _ : ℝ => (0 : ℝ)) b = id := by
    funext x
    simp [affineSpectralPosition]
  have hLog :
      HasDerivWithinAt (fun b => ∫ x, (Complex.log (w b-(x : ℂ))).im ∂μ)
        (∫ x, ((-w')*f x).im ∂μ) s a := by
    simpa only [affineLogArgument,affineSpectralKernel,hId,id_eq,
      Complex.ofReal_zero,zero_sub] using hArg
  have hF : Integrable f μ := integrable_spectralCauchyKernel μ hHeight
  have hInt : (∫ x, ((-w')*f x).im ∂μ) = ((-w')*m a).im := by
    have hI := integral_im (hF.const_mul (-w'))
    change (∫ x, ((-w')*f x).im ∂μ) = (∫ x, (-w')*f x ∂μ).im at hI
    rw [integral_const_mul,show (∫ x, f x ∂μ) = m a from (hFixed a ha).symm] at hI
    exact hI
  rw [hInt] at hLog
  have hQuad := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt a
    ((hT.mul (hDm.pow 2)).div_const 2)
  have hDer := ((hLog.add hQuad).div_const Real.pi).const_sub (1 : ℝ)
  have hCoeff : -(((-w')*m a).im +
      ((1*(m a)^2+(a : ℂ)*((2 : ℂ)*(m a)^(2-1)*u))/2).im)/Real.pi =
      (z'*m a+(m a)^2/2).im/Real.pi := by
    rw [← Complex.add_im,← Complex.neg_im]
    congr 2
    unfold w'
    ring
  convert hDer using 1
  · funext b
    simp only [spectralMeasureFreeCDFAt,affineFreeCDFAt,affineLogArgument,hId,id_eq,
      Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Function.comp_apply,Complex.imCLM_apply,w]
  simpa only [Complex.imCLM_apply,Nat.cast_ofNat,neg_div,Pi.pow_apply] using hCoeff.symm

/-- In the manuscript's sign convention the real-energy cumulative
velocity is `(E′ + Re m) Im m / π`. -/
theorem hasDerivWithinAt_spectralMeasureFreeCDFAt_time_real
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : Set ℝ} {a : ℝ}
    (ha : a ∈ s) (ha₀ : 0 < a) {E : ℝ → ℝ} {m : ℝ → ℂ} {E' : ℝ}
    (hE : HasDerivWithinAt E E' s a) (hM : ContinuousWithinAt m s a)
    (hHeight : 0 < ((E a : ℂ)+(a : ℂ)*m a).im)
    (hFixed : ∀ b ∈ s, m b = spectralMeasureStieltjes μ ((E b : ℂ)+(b : ℂ)*m b)) :
    HasDerivWithinAt (fun b => spectralMeasureFreeCDFAt μ b (E b : ℂ) (m b))
      ((E'+(m a).re)*(m a).im/Real.pi) s a := by
  have hZ : HasDerivWithinAt (fun b => (E b : ℂ)) (E' : ℂ) s a :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt a hE
  have hD := hasDerivWithinAt_spectralMeasureFreeCDFAt_time μ ha ha₀ hZ hM
    (by rw [Complex.ofReal_im]) hHeight hFixed
  have hI : (((E' : ℂ)*m a+(m a)^2/2).im) = (E'+(m a).re)*(m a).im := by
    rw [Complex.add_im,Complex.im_ofReal_mul,pow_two]
    have hTwo : ((m a*m a)/2).im = (m a).re*(m a).im := by
      rw [div_eq_mul_inv,show (2 : ℂ)⁻¹ = ((1/2 : ℝ):ℂ) by norm_num,mul_comm,
        Complex.im_ofReal_mul,Complex.mul_im]
      ring
    rw [hTwo]
    ring
  rwa [hI] at hD

end LevyProbe
