module

public import Gaussian.SpectralMeasureTailDyadic
public import Gaussian.SpectralMeasureComplexLipschitz

/-! The initial mixed real rate is bounded by its number of dyadic Poisson scales. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

private theorem norm_spectralMeasureStieltjes_le_of_height_ge
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {w : ℂ} {r U : ℝ} (hr : 0 < r)
    (hwr : r ≤ w.im) (m : ℕ) (hm : 1 ≤ (2 : ℝ)^m*r)
    (hAnchor : ∀ η ≥ r, (spectralMeasureStieltjes μ ⟨w.re,η⟩).im ≤ U) :
    ‖spectralMeasureStieltjes μ w‖ ≤ 2*U+(1+5*(m : ℝ)*U) := by
  let J := Icc (w.re-r) (w.re+r)
  let f := spectralCauchyKernel w
  have hw : 0 < w.im := hr.trans_le hwr
  have hμ := (measureReal_heightBall_div_le_im_spectralMeasureStieltjes μ
    (w := (⟨w.re,r⟩ : ℂ)) hr).trans (hAnchor r le_rfl)
  have hMass : μ.real J ≤ U*(2*r) := (div_le_iff₀ (by positivity : 0 < 2*r)).mp hμ
  have hCore : ‖∫ x in J, f x ∂μ‖ ≤ 2*U := by
    have hPoint (x : ℝ) (_ : x ∈ J) : ‖f x‖ ≤ r⁻¹ :=
      (norm_spectralCauchyKernel_le_inv_height hw x).trans (inv_anti₀ hr hwr)
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ J) hPoint).trans ?_
    exact (mul_le_mul_of_nonneg_left hMass (inv_nonneg.mpr hr.le)).trans_eq
      (by field_simp [hr.ne'])
  have hDyadic (j : ℕ) (_ : j < m) :
      (spectralMeasureStieltjes μ ⟨w.re,(2 : ℝ)^j*r⟩).im ≤ U := by
    apply hAnchor
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hr.le
  have hTail := norm_setIntegral_spectralCauchyKernel_compl_le_dyadic μ hw hr m hm hDyadic
  change ‖∫ x, f x ∂μ‖ ≤ _
  rw [← integral_add_compl (s := J) measurableSet_Icc (integrable_spectralCauchyKernel μ hw)]
  exact (norm_add_le _ _).trans (add_le_add hCore hTail)

/-- A uniform squared-pole estimate below the first Poisson scale allows
that scale to be reached without a loss depending on the actual height.
Above it each dyadic shell contributes a bounded amount. -/
theorem norm_spectralMeasureStieltjes_le_dyadic_of_pole_height
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {w : ℂ} (hw : 0 < w.im) {r U B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (m : ℕ) (hm : 1 ≤ (2 : ℝ)^m*r)
    (hAnchor : ∀ η ≥ r, (spectralMeasureStieltjes μ ⟨w.re,η⟩).im ≤ U)
    (hPole : ∀ η ∈ Ioc 0 r,
      ‖∫ x, (spectralCauchyKernel (⟨w.re,η⟩ : ℂ) x)^2 ∂μ‖ ≤ B) :
    ‖spectralMeasureStieltjes μ w‖ ≤ B*r+2*U+(1+5*(m : ℝ)*U) := by
  by_cases hHeight : r ≤ w.im
  · exact (norm_spectralMeasureStieltjes_le_of_height_ge μ hr hHeight m hm hAnchor).trans
      (by linarith only [mul_nonneg hB hr.le])
  let v : ℂ := ⟨w.re,r⟩
  have hv : 0 < v.im := hr
  have hVert : ‖w-v‖ ≤ r := by
    have hEq : w-v = ((w.im-r : ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [v,Complex.mul_im,Complex.mul_re]
    rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hHeight))]
    linarith only [hw]
  have hSeg (a : ℝ) (ha : a ∈ Icc 0 1) :
      ‖∫ x, (spectralCauchyKernel (v+(a:ℂ)*(w-v)) x)^2 ∂μ‖ ≤ B := by
    have hEq : v+(a:ℂ)*(w-v) = (⟨w.re,(1-a)*r+a*w.im⟩ : ℂ) := by
      apply Complex.ext
      · simp [v,Complex.add_re,Complex.sub_re,Complex.mul_re]
      · simp only [v,Complex.add_im,Complex.sub_im,Complex.im_ofReal_mul]
        ring
    have h1 : 0 ≤ 1-a := sub_nonneg.mpr ha.2
    have hLe : (1-a)*r+a*w.im ≤ r := by
      have h := mul_le_mul_of_nonneg_left (le_of_not_ge hHeight) ha.1
      linarith only [h]
    have hLo : 0 < (1-a)*r+a*w.im := by
      have h := mul_le_mul_of_nonneg_left (le_of_not_ge hHeight) h1
      nlinarith only [h,hw]
    rw [hEq]
    exact hPole _ ⟨hLo,hLe⟩
  have hDiff := norm_spectralMeasureStieltjes_sub_le_of_segment_bound μ hw hv B hSeg
  have hTri := norm_sub_le_norm_sub_add_norm_sub (spectralMeasureStieltjes μ w)
    (spectralMeasureStieltjes μ v) 0
  rw [sub_zero,sub_zero] at hTri
  have hUpper := norm_spectralMeasureStieltjes_le_of_height_ge μ (w := v) hr le_rfl m hm hAnchor
  exact (hTri.trans (add_le_add (hDiff.trans (mul_le_mul_of_nonneg_left hVert hB)) hUpper)).trans_eq
    (by ring)

end LevyProbe
