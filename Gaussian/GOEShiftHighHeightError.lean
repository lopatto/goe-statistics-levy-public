module

public import Gaussian.GOEShiftCovarianceCDFError
public import Gaussian.GOEShiftGlobalSlope
public import Gaussian.ShiftHelfferHolomorphicStripBound
public import Gaussian.ShiftInverseHeightIntegrals

/-! Quantifying the positive-height part of the GOE characteristic error. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

namespace LevyProbe

/-- The GOE nonreal strip costs the inverse lower height, the logarithmic
height ratio, and the explicit cutoff-band contribution. -/
theorem norm_integral_goeShiftCharacteristicComplexResidual_highStrip_le
    {n : ℕ} (hn : 0 < n) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ w ∈ G, ∀ u : ℝ,
      |(empiricalSpectralMeasure w).real (Iic u) - goeSemicircleMeasure.real (Iic u)| ≤ δ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    (hχ : ContDiff ℝ 1 χ)
    {C₁ : ℝ} (hC₁ : ∀ x, |deriv f x| ≤ C₁)
    {a b r H d : ℝ} (hab : a ≤ b) (hr : 0 < r) (hrH : r ≤ H) (hd : 0 < d)
    (ha : deriv f a = 0) (hb : deriv f b = 0) (hχH : χ H = 0)
    (hχ₁ : ∀ y ∈ Icc r H, |χ y| ≤ 1)
    (hχband : ∀ y ∈ Icc r H, deriv χ y ≠ 0 → H/2 ≤ y)
    (hEdge : ∀ x ∈ Icc a b, deriv f x ≠ 0 → d ≤ |x-2| ∧ d ≤ |x+2|)
    (s : ℝ) :
    let U := goeShiftLoopQuadraticErrorCoefficient n δ ((goe n).real Gᶜ) f s
    let V := goeShiftLoopLinearErrorCoefficient δ ((goe n).real Gᶜ) f C₁ s
    let L₁ := ∫ x in a..b, |deriv f x|
    let L₀ := ∫ x in a..b, |f x|
    let T := ∫ y in r..H, |deriv χ y|
    ‖∫ y in r..H, ∫ x in a..b,
        helfferDbarTwice f χ x y * goeShiftCharacteristicComplexResidual n f s
          ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤
      L₁ * (2*(d⁻¹*U)*r⁻¹ + (d⁻¹*V)*(1+Real.log (H/r))) +
        L₀ * T * (Real.sqrt H)⁻¹ * (U*(H/2)⁻¹^2 + V*(H/2)⁻¹) := by
  intro U V L₁ L₀ T
  let F := goeShiftCharacteristicComplexResidual n f s
  let P (y : ℝ) := (d⁻¹*U)*y⁻¹^2 + (d⁻¹*V)*y⁻¹
  let Q := (Real.sqrt H)⁻¹ * (U*(H/2)⁻¹^2+V*(H/2)⁻¹)
  have hH : 0 < H := hr.trans_le hrH
  have hU : 0 ≤ U := by
    have hL : 0 ≤ ∫ x, |deriv f x| := integral_nonneg fun _ => abs_nonneg _
    dsimp only [U, goeShiftLoopQuadraticErrorCoefficient]
    positivity
  have hV : 0 ≤ V := by
    have hC : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
    have hL : 0 ≤ ∫ x, |deriv (deriv f) x| := integral_nonneg fun _ => abs_nonneg _
    dsimp only [V, goeShiftLoopLinearErrorCoefficient]
    positivity
  have hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0} :=
    differentiableOn_goeShiftCharacteristicComplexResidual n (hf.of_le (by norm_num)) hC₁ s
  have hY (y : ℝ) (hy : y ∈ [[r,H]]) : 0 < y := by
    rw [uIcc_of_le hrH] at hy
    exact hr.trans_le hy.1
  have hPc : ContinuousOn P [[r,H]] := by
    have hI : ContinuousOn (fun y : ℝ => y⁻¹) [[r,H]] :=
      continuousOn_id.inv₀ fun y hy => (hY y hy).ne'
    exact (continuousOn_const.mul (hI.pow 2)).add (continuousOn_const.mul hI)
  have hPI : IntervalIntegrable (fun y => |χ y| *P y) volume r H :=
    (hχ.continuous.abs.continuousOn.mul hPc).intervalIntegrable
  have hQI : IntervalIntegrable (fun y => |deriv χ y| *Q) volume r H :=
    (hχ.continuous_deriv_one.abs.intervalIntegrable r H).mul_const Q
  have hP (x : ℝ) (hx : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[r,H]]) (hfx : deriv f x ≠ 0) :
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ P y := by
    rw [uIcc_of_le hab] at hx
    have hD := hEdge x hx hfx
    have hy₀ := hY y hy
    have hE := norm_goeShiftCharacteristicComplexResidual_le hn hG hδ₀ hδ hf hfs hC₁ s x hy₀.ne'
    have hB := inv_anti₀ hd (le_norm_goeSemicircleSlope_of_edge_separation x hy₀.ne' hd.le hD.1 hD.2)
    dsimp only at hE
    simp only [abs_of_pos hy₀] at hE
    exact (hE.trans (mul_le_mul_of_nonneg_right hB (by positivity))).trans_eq (by dsimp only [P]; ring)
  have hQ (x : ℝ) (_ : x ∈ [[a,b]]) (y : ℝ) (hy : y ∈ [[r,H]]) (hyχ : deriv χ y ≠ 0) :
      ‖F ((x : ℂ)+(y : ℂ)*Complex.I)‖ ≤ Q := by
    have hy₀ := hY y hy
    rw [uIcc_of_le hrH] at hy
    have hyH := hχband y hy hyχ
    have hE := norm_goeShiftCharacteristicComplexResidual_le hn hG hδ₀ hδ hf hfs hC₁ s x hy₀.ne'
    dsimp only at hE
    simp only [abs_of_pos hy₀] at hE
    have hB := sqrt_two_mul_abs_height_le_norm_goeSemicircleSlope x hy₀.ne'
    rw [abs_of_pos hy₀] at hB
    have hS := (Real.sqrt_le_sqrt (show H ≤ 2*y by linarith only [hyH])).trans hB
    have hInv := inv_anti₀ (Real.sqrt_pos.mpr hH) hS
    have hYinv : y⁻¹ ≤ (H/2)⁻¹ := inv_anti₀ (half_pos hH) hyH
    refine hE.trans (mul_le_mul hInv (add_le_add ?_ ?_) (by positivity) (by positivity))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hy₀.le) hYinv 2) hU
    · exact mul_le_mul_of_nonneg_left hYinv hV
  have hStrip := norm_integral_interval_helfferDbarTwice_mul_of_holomorphic_le
    hf hχ hab hrH (fun y hy => (hY y hy).ne') ha hb hχH hF hPI hQI hP hQ
  have hCore := integral_abs_cutoff_mul_inverseHeightEnvelope_le hr hrH
    (mul_nonneg (inv_nonneg.mpr hd.le) hU) (mul_nonneg (inv_nonneg.mpr hd.le) hV)
    hχ.continuous hχ₁
  have hL₁ : 0 ≤ L₁ := intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
  refine hStrip.trans ?_
  rw [intervalIntegral.integral_mul_const]
  apply (add_le_add (mul_le_mul_of_nonneg_left hCore hL₁) le_rfl).trans_eq
  dsimp only [Q, T]
  ring

end LevyProbe
