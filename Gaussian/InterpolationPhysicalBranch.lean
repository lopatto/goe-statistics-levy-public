module

public import Gaussian.InterpolationReferenceMass
public import Gaussian.SpectralMeasureBulkBoundary

/-! The physical subordination branch of the normalized interpolation reference. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A continuous, strictly increasing label segment gives a physical real-axis
branch in its interior. The endpoint and exterior atoms may overlap at the edges. -/
theorem freeSpectralMeasureStieltjes_interpolationReference_boundary
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {path : ℝ → ℝ} (hPath : Measurable path)
    (hCont : ContinuousOn path (Icc (lo : ℝ) (hi : ℝ)))
    (hStrict : StrictMonoOn path (Icc (lo : ℝ) (hi : ℝ)))
    (particles : Fin n → ℝ) {L E t r : ℝ} (hL : 0 < L)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
      |path x-path y| ≤ L*|x-y|)
    (ht : 0 < t) (hr : Real.sqrt t < r)
    (hLow : path lo+Real.sqrt t+r ≤ E)
    (hHigh : E+Real.sqrt t+r ≤ path hi) :
    let μ := interpolationReferenceMeasure p lo hi path particles
    let m := freeSpectralMeasureStieltjes μ t (E : ℂ)
    ((n : ℝ)*L)⁻¹ ≤ m.im ∧ spectralMeasureStieltjes μ ((E : ℂ)+(t : ℂ)*m) = m ∧
      Tendsto (fun η : ℝ => freeSpectralMeasureStieltjes μ t ((E : ℂ)+(η : ℂ)*Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 m) := by
  intro μ m
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h
    hPath particles
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)
  have hC : 0 < 2/((n : ℝ)*L) := div_pos (by norm_num) (mul_pos hN hL)
  have hMass : ∀ e : ℝ, |e-E| ≤ Real.sqrt t → ∀ y ∈ Ioo (0 : ℝ) r,
      (2/((n : ℝ)*L))*y ≤ μ.real (Icc (e-y) (e+y)) := by
    intro e he y hy
    have he' := abs_le.mp he
    exact interpolationReferenceMeasure_real_ball_ge hp₀ hp₁ h hPath hCont hStrict particles
      hL hLip hy.1.le (by linarith only [hLow,he'.1,hy.2]) (by linarith only [hHigh,he'.2,hy.2])
  have hResult := freeSpectralMeasureStieltjes_bulk_boundary μ ht hC hr hMass
  have hSwap : (2/((n : ℝ)*L))/2 = ((n : ℝ)*L)⁻¹ := by ring
  simpa only [hSwap,m] using hResult

/-- The local mass bound gives a uniform stability denominator wherever the
imaginary transform has a uniform upper bound. -/
theorem min_half_density_div_upper_le_re_subordination_denominator
    (μ : Measure ℝ) [IsFiniteMeasure μ] {z w m : ℂ} {t c C : ℝ}
    (hη : 0 ≤ z.im) (ht : 0 < t) (hc : 0 ≤ c) (hC : 0 < C)
    (hw : 0 < w.im) (hW : w = z+(t : ℂ)*m) (hM : m = spectralMeasureStieltjes μ w)
    (hUpper : m.im ≤ C) (hMass : c*w.im ≤ μ.real (Icc (w.re-w.im) (w.re+w.im))) :
    min (1/2 : ℝ) (c/(4*C)) ≤
      ((1 : ℂ)-(t : ℂ)*∫ x, (spectralCauchyKernel w x)^2 ∂μ).re := by
  let I := ∫ x, (spectralCauchyKernel w x).im^2 ∂μ
  have hY : w.im = z.im+t*m.im := by
    simpa only [Complex.add_im,Complex.im_ofReal_mul] using congrArg Complex.im hW
  rw [re_subordination_denominator μ hw hW hM]
  by_cases hHalf : w.im/2 ≤ z.im
  · apply (min_le_left _ _).trans
    have hQ : (1/2 : ℝ) ≤ z.im/w.im := (le_div_iff₀ hw).mpr (by linarith only [hHalf])
    exact hQ.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)))
  · apply (min_le_right _ _).trans
    have hLimit : w.im ≤ 2*t*C := by
      have hTop := mul_le_mul_of_nonneg_left hUpper ht.le
      linarith only [hY,lt_of_not_ge hHalf,hTop]
    have hTime : (2*C)⁻¹ ≤ t/w.im := by
      rw [← one_div,div_le_div_iff₀ (by positivity : 0 < 2*C) hw]
      linarith only [hLimit]
    have hSq : c/(4*w.im) ≤ I := by
      have h := (div_le_div_of_nonneg_right hMass (by positivity : 0 ≤ 4*w.im^2)).trans
        (measureReal_heightBall_div_le_integral_im_spectralCauchyKernel_sq μ hw)
      rwa [show c*w.im/(4*w.im^2)=c/(4*w.im) by field_simp [hw.ne']] at h
    calc
      c/(4*C) = (c/2)*(2*C)⁻¹ := by ring
      _ ≤ (c/2)*(t/w.im) := mul_le_mul_of_nonneg_left hTime (by positivity)
      _ = (2*t)*(c/(4*w.im)) := by ring
      _ ≤ (2*t)*I := mul_le_mul_of_nonneg_left hSq (by positivity)
      _ ≤ z.im/w.im+2*t*I := le_add_of_nonneg_left (div_nonneg hη hw.le)

end LevyProbe
