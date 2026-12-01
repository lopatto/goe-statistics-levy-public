module

public import Gaussian.GOEShiftGaussianApproximation
public import Gaussian.GOEShiftHeightCutoff

/-! Discharging the GOE-specific count event and contour cutoff uniformly. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Interval Topology

namespace LevyProbe

/-- Every family of compact GOE shift tests with the mesoscopic norms has
a Gaussian characteristic approximation with the finite expectation and
the exact semicircle variance. The probability event and analytic height
cutoff are taken from the GOE and smooth-bump laws. -/
theorem eventually_norm_charFun_goe_shift_sub_gaussianReal_le_power
    {q M : ℝ} (hq : 0 < q) (hq' : q < 1/128) (hM : 0 ≤ M) (f : ℕ → ℝ → ℝ)
    (hTest : ∀ᶠ n : ℕ in atTop,
      ContDiff ℝ 2 (f n) ∧ HasCompactSupport (f n) ∧
      (∀ x ∉ Icc (-6) 6, f n x = 0) ∧
      (∀ x : ℝ, 1 < |x| → |x| < 3 → deriv (f n) x = 0 ∧ deriv (deriv (f n)) x = 0) ∧
      (∫ x, |f n x|) ≤ M ∧ (∫ x, |deriv (f n) x|) ≤ M ∧
      (∫ x, |deriv (deriv (f n)) x|) ≤ M*(n : ℝ)^(1-64*q) ∧
      (∀ x, |deriv (f n) x| ≤ M*(n : ℝ)^(1-64*q))) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s| ≤ (n : ℝ)^q →
      let μ := goe n
      let m := ∫ w, shiftSpectralStatistic (f n) w ∂μ
      ‖charFun (μ.map (shiftSpectralStatistic (f n))) s -
        charFun (gaussianReal m (goeShiftGaussianVariance (f n))) s‖ ≤ C*(n : ℝ)^(-3*q) := by
  obtain ⟨B, hB, hHeight⟩ := exists_scaledShiftHeightCutoff_bounds hq hq'
  let K := M+B
  have hK : 0 ≤ K := add_nonneg hM hB.le
  let C := (2*Real.pi)⁻¹ * goeShiftHeightRateConstant q K
  have hC : 0 ≤ C := mul_nonneg (by positivity) (goeShiftHeightRateConstant_nonneg hq.le hK)
  refine ⟨C+1, add_pos_of_nonneg_of_pos hC zero_lt_one, ?_⟩
  filter_upwards [hTest, hHeight, eventually_exists_goe_empiricalSpectralMeasure_CDF_discrepancy_le hq 10,
    eventually_gt_atTop (0 : ℕ)] with n hF hHeight hGOE hn
  intro s hs μ m
  obtain ⟨hf, hfs, hoff, hEdge, hL₀, hL₁, hL₂, hSup⟩ := hF
  obtain ⟨G, hG, hp, hCDF⟩ := hGOE
  have hCDF' (w : UpperEntries n) (hw : w ∈ G) (x : ℝ) :
      |(empiricalSpectralMeasure w).real (Iic x) - goeSemicircleMeasure.real (Iic x)| ≤ (n : ℝ)^(q-1) := by
    rw [goeSemicircleMeasure_real_Iic]
    exact (hCDF w hw x).2
  let R := (n : ℝ)^(32*q-1)
  let H := (n : ℝ)^(-q)
  let χ := scaledShiftCutoff (H/2)
  obtain ⟨hr, hχ, hχs, heven, hflat, hχoff, hχH, hχ₁, hχband, hχnorm⟩ := hHeight
  have hfOff (x : ℝ) (hx : x ∉ Icc (-7) 7) : f n x = 0 :=
    hoff x (fun hm => hx ⟨by linarith only [hm.1],by linarith only [hm.2]⟩)
  have hDerivOff (x : ℝ) (hx : x ∉ Icc (-6) 6) : deriv (f n) x = 0 := by
    have hm : ∀ᶠ y in 𝓝 x, y ∉ Icc (-6 : ℝ) 6 := isClosed_Icc.isOpen_compl.mem_nhds hx
    have he : f n =ᶠ[𝓝 x] fun _ => 0 := hm.mono hoff
    rw [he.deriv_eq, deriv_const]
  have hEdgeDistance (x : ℝ) (hx : ¬(1 < |x| ∧ |x| < 3)) :
      1 ≤ |x-2| ∧ 1 ≤ |x+2| := by
    rcases le_or_gt |x| 1 with h | h
    · have hx₁ := abs_le.mp h
      exact ⟨(show 1 ≤ -(x-2) by linarith only [hx₁.2]).trans (neg_le_abs _),
        (show 1 ≤ x+2 by linarith only [hx₁.1]).trans (le_abs_self _)⟩
    · have h₃ : 3 ≤ |x| := le_of_not_gt fun h' => hx ⟨h,h'⟩
      by_cases h₀ : 0 ≤ x
      · rw [abs_of_nonneg h₀] at h₃
        exact ⟨(show 1 ≤ x-2 by linarith only [h₃]).trans (le_abs_self _),
          (show 1 ≤ x+2 by linarith only [h₃]).trans (le_abs_self _)⟩
      · rw [abs_of_nonpos (le_of_not_ge h₀)] at h₃
        exact ⟨(show 1 ≤ -(x-2) by linarith only [h₃]).trans (neg_le_abs _),
          (show 1 ≤ -(x+2) by linarith only [h₃]).trans (neg_le_abs _)⟩
  have hEdge₁ (x : ℝ) (hx : deriv (f n) x ≠ 0) : 1 ≤ |x-2| ∧ 1 ≤ |x+2| :=
    hEdgeDistance x (fun h => hx (hEdge x h.1 h.2).1)
  have hEdge₂ (x : ℝ) (hx : deriv (deriv (f n)) x ≠ 0) : 1 ≤ |x-2| ∧ 1 ≤ |x+2| :=
    hEdgeDistance x (fun h => hx (hEdge x h.1 h.2).2)
  have hMK : M ≤ K := le_add_of_nonneg_right hB.le
  have hKB : B ≤ K := le_add_of_nonneg_left hM
  have hP : 0 ≤ (n : ℝ)^(1-64*q) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hResult := norm_charFun_goe_centeredShift_sub_gaussianReal_le_power hn hq hq'
    hG hp hCDF' hf hχ hfs hχs hK hSup (mul_le_mul_of_nonneg_right hMK hP)
    (hL₀.trans hMK) (hL₁.trans hMK) (hL₂.trans (mul_le_mul_of_nonneg_right hMK hP))
    (by norm_num : (-7:ℝ) ≤ 7) hfOff (hDerivOff (-7) (by norm_num))
    (hDerivOff 7 (by norm_num)) hflat heven hEdge₁ hEdge₂ hs hr hχoff hχH hχ₁ hχband (hχnorm.trans hKB)
  rw [norm_charFun_goe_shift_sub_gaussianReal_eq_centered n hf.continuous.measurable s]
  exact hResult.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end LevyProbe
