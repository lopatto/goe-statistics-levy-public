module

public import Gaussian.AffineLogArgumentBoundary
public import Gaussian.SpectralMeasureFreeCDF
public import Gaussian.SpectralMeasurePoissonMass

/-! Initial-rank continuity of the mixed free cumulative. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- At zero variance, the real logarithmic primitive is the full left mass. -/
theorem spectralMeasureFreeCDFAt_zero_real_eq_measureReal_Iic
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) (m : ℂ) :
    spectralMeasureFreeCDFAt μ 0 (E : ℂ) m = μ.real (Iic E) := by
  classical
  have hArg (x : ℝ) : affineLogArgument id (fun _ : ℝ => 0) 0 (E : ℂ) x =
      (Ioi E).indicator (fun _ => Real.pi) x := by
    rw [affineLogArgument,Complex.log_im]
    simp only [affineSpectralPosition,id_eq,mul_zero,add_zero,← Complex.ofReal_sub]
    by_cases h : E < x
    · rw [Complex.arg_ofReal_of_neg (sub_neg.mpr h),Set.indicator_of_mem h]
    · rw [Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr (le_of_not_gt h)),Set.indicator_of_notMem h]
  have hMass := measureReal_add_measureReal_compl (μ := μ) (s := Iic E) measurableSet_Iic
  rw [compl_Iic,probReal_univ] at hMass
  unfold spectralMeasureFreeCDFAt affineFreeCDFAt
  simp only [Complex.ofReal_zero,zero_mul,add_zero,zero_div,Complex.zero_im]
  simp_rw [hArg]
  rw [integral_indicator measurableSet_Ioi,integral_const,Measure.real,Measure.restrict_apply_univ]
  have hCalc : (μ (Ioi E)).toReal • Real.pi/Real.pi = μ.real (Ioi E) := by
    rw [smul_eq_mul,mul_div_cancel_right₀ _ Real.pi_pos.ne']
    rfl
  rw [hCalc]
  linarith only [hMass]

private theorem im_time_mul_sq_div_two (m : ℂ) (t : ℝ) :
    ((t : ℂ)*m^2/2).im = (((t : ℂ)*m).re)*m.im := by
  rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((1/2 : ℝ) : ℂ) by norm_num,
    mul_comm _ ((1/2 : ℝ) : ℂ),Complex.im_ofReal_mul,Complex.im_ofReal_mul,
    Complex.re_ofReal_mul,pow_two,Complex.mul_im]
  ring

/-- The positive-time physical cumulative converges to the starting
left mass at every atom-free energy, even along a moving energy path. -/
theorem tendsto_spectralMeasureFreeCDFAt_time_zero
    {Y : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {l : Filter Y} [l.IsCountablyGenerated] {t E : Y → ℝ} {m : Y → ℂ} {E₀ C : ℝ}
    (hT : Tendsto t l (𝓝 0)) (hE : Tendsto E l (𝓝 E₀)) (hC : 0 ≤ C)
    (hGood : ∀ᶠ y in l, 0 < t y ∧ 0 < (m y).im ∧ (m y).im ≤ C ∧
      spectralMeasureStieltjes μ ((E y : ℂ)+(t y : ℂ)*m y) = m y)
    (hNoAtom : μ {E₀} = 0) :
    Tendsto (fun y => spectralMeasureFreeCDFAt μ (t y) (E y : ℂ) (m y))
      l (𝓝 (μ.real (Iic E₀))) := by
  let z := fun y => (E y : ℂ)
  let w := fun y => z y+(t y : ℂ)*m y
  let F := fun y => ((t y : ℂ)*m y^2/2).im
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hT
  have hSqrt : Tendsto (fun y => Real.sqrt (t y)) l (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using hS
  have hShiftB : ∀ᶠ y in l, ‖(t y : ℂ)*m y‖ ≤ Real.sqrt (t y) :=
    hGood.mono fun y hy => norm_subordination_shift_le_sqrt μ hy.1
      (by rw [Complex.ofReal_im]) hy.2.1 hy.2.2.2
  have hShift : Tendsto (fun y => (t y : ℂ)*m y) l (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hShiftB hSqrt
  have hZ : Tendsto z l (𝓝 (E₀ : ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp hE
  have hW : Tendsto w l (𝓝 (E₀ : ℂ)) := by
    simpa only [w,add_zero] using hZ.add hShift
  have hHeight : ∀ᶠ y in l, 0 < (w y).im := hGood.mono fun y hy => by
    simp only [w,z,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos hy.1 hy.2.1
  have hNo : ∀ᵐ x ∂μ, affineSpectralPosition id (fun _ : ℝ => 0) (0 : ℝ) x ≠ E₀ := by
    simp only [affineSpectralPosition,id_eq,mul_zero,add_zero,ae_iff,not_not]
    exact hNoAtom
  have hArg := tendsto_integral_affineLogArgument_at_real μ measurable_id measurable_const
    (a := fun _ => 0) tendsto_const_nhds hW hHeight hNo
  have hQ : Tendsto F l (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (by simpa only [zero_mul] using hSqrt.mul_const C)
    filter_upwards [hGood,hShiftB] with y hy hb
    change |((t y : ℂ)*m y^2/2).im| ≤ _
    rw [im_time_mul_sq_div_two,abs_mul,abs_of_pos hy.2.1]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans hb) hy.2.2.1 hy.2.1.le (Real.sqrt_nonneg _)
  have hOne : Tendsto (fun _ : Y => (1 : ℝ)) l (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have hResult := hOne.sub ((hArg.add hQ).div_const Real.pi)
  have he := spectralMeasureFreeCDFAt_zero_real_eq_measureReal_Iic μ E₀ 0
  have hL : 1-((∫ x, affineLogArgument id (fun _ : ℝ => 0) 0 (E₀ : ℂ) x ∂μ)+0)/Real.pi =
      μ.real (Iic E₀) := by
    simpa only [spectralMeasureFreeCDFAt,affineFreeCDFAt,Complex.ofReal_zero,zero_mul,add_zero,
      zero_div,Complex.zero_im] using he
  rw [hL] at hResult
  exact hResult.congr' (Eventually.of_forall fun _ => rfl)

end LevyProbe
