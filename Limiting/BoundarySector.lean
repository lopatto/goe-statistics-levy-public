module

public import Limiting.BoundaryRepresentation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The scalar sector map and uniqueness at real spectral parameters. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- The real-energy map takes the open sector into itself. -/
theorem sectorInterior_phi_of_real {α E : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {w : ℂ} (hw : sectorInterior (α / 2) w) : sectorInterior (α / 2) (phi α (E : ℂ) w) := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  let : IsProbabilityMeasure (positiveStableMeasure (α / 2)) :=
    isProbabilityMeasure_positiveStableMeasure hp hp₁
  have hw₀ : w ≠ 0 := by intro h; simpa [h] using hw.1
  rw [phi_eq_integral_stableDenominator_real hα hα₂ (sectorInterior_sector hp.le hp₁.le hw) hw₀]
  apply sectorInterior_integral hp hp₁ (integrable_stableDenominator_inversePower hp hp₁ hw₀)
  filter_upwards [ae_pos_positiveStableMeasure hp hp₁] with l hl
  apply sectorInterior_cpow_neg hp hp₁
  rw [re_stableDenominator_at_real]
  exact mul_pos hl (re_cpow_inv_pos hp hw)

private theorem cpow_im_sign_on_imaginaryAxis {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {v : ℂ} (hRe : v.re = 0) (hs : s = 1 ∨ s = -1) (hIm : 0 < s * v.im) :
    0 < s * (v ^ (p : ℂ)).im ∧ s * (v ^ ((-p : ℝ) : ℂ)).im < 0 := by
  have hv₀ : v ≠ 0 := by intro h; simp [h] at hIm
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
  have hsin : 0 < Real.sin (Real.pi / 2 * p) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [Complex.cpow_ofReal_im, Complex.cpow_ofReal_im]
  rcases hs with rfl | rfl
  · have harg := Complex.arg_eq_pi_div_two_iff.mpr ⟨hRe, by simpa using hIm⟩
    rw [harg, mul_neg, Real.sin_neg, one_mul, one_mul]
    exact ⟨mul_pos (Real.rpow_pos_of_pos hv _) hsin,
      mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hv _) (neg_neg_of_pos hsin)⟩
  · have harg := Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hRe, by linarith⟩
    have hθ := neg_mul (Real.pi / 2) p
    have hθ' : -(Real.pi / 2) * -p = Real.pi / 2 * p := neg_mul_neg _ _
    simp only [harg, hθ, hθ', Real.sin_neg, neg_one_mul, mul_neg, neg_neg]
    exact ⟨mul_pos (Real.rpow_pos_of_pos hv _) hsin,
      neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hv _) hsin)⟩

/-- `SmallE`: no nonzero boundary ray point is fixed. At large values of the stable variable,
the inverse moment points toward the ray opposite the proposed fixed point. -/
theorem sectorInterior_of_real_fixedPoint {α E : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {w : ℂ} (hw : sector (α / 2) w) (hw₀ : w ≠ 0) (hfix : phi α (E : ℂ) w = w) :
    sectorInterior (α / 2) w := by
  let p := α / 2
  let μ := positiveStableMeasure p
  let θ := Real.pi * p / 2
  let k := Real.tan θ
  let u := w ^ ((p⁻¹ : ℝ) : ℂ)
  have hp : 0 < p := by dsimp [p]; linarith
  have hp₁ : p < 1 := by dsimp [p]; linarith
  let : IsProbabilityMeasure μ := isProbabilityMeasure_positiveStableMeasure hp hp₁
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hk : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two hθ (by dsimp [θ]; nlinarith [Real.pi_pos])
  have hwRe := sector_re_pos_of_ne_zero hp hp₁ hw hw₀
  by_contra hInt
  have hBoundary : |w.im| = k * w.re := by
    refine le_antisymm ((sector_iff_abs_im_le hp hp₁ w).mp hw).2 ?_
    exact le_of_not_gt (fun h => hInt ((sectorInterior_iff_abs_im_lt hp hp₁ w).mpr ⟨hwRe, h⟩))
  have huRe : u.re = 0 := by
    refine le_antisymm (le_of_not_gt fun h => hInt ?_) (re_cpow_inv_nonneg hp hp₁.le hw)
    rw [← cpow_inv_cpow_eq hp hp₁.le hw]
    exact sectorInterior_cpow_pos hp hp₁ h
  have hu₀ : u ≠ 0 := by intro h; exact hw₀ ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have huIm : u.im ≠ 0 := by intro h; exact hu₀ (Complex.ext (by simpa using huRe) (by simpa using h))
  let s : ℝ := if 0 < u.im then 1 else -1
  have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp_all
  have hsU : 0 < s * u.im := by
    unfold s
    split_ifs with h
    · simpa using h
    · simp only [neg_one_mul, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt h) huIm
  have hsW : 0 < s * w.im := by
    rw [← cpow_inv_cpow_eq hp hp₁.le hw]
    exact (cpow_im_sign_on_imaginaryAxis hp hp₁ huRe hs hsU).1
  have hsw : s * w.im = |w.im| := by
    rcases hs with h | h
    · rw [h, one_mul] at hsW ⊢
      exact (abs_of_pos hsW).symm
    · rw [h, neg_one_mul] at hsW ⊢
      exact (abs_of_neg (neg_pos.mp hsW)).symm
  let f (l : ℝ) := stableDenominator p (E : ℂ) w l ^ ((-p : ℝ) : ℂ)
  let g (l : ℝ) := k * (f l).re - s * (f l).im
  have hf : Integrable f μ := integrable_stableDenominator_inversePower hp hp₁ hw₀
  have hg : Integrable g μ := (hf.re.const_mul k).sub (hf.im.const_mul s)
  have hAB (l : ℝ) (hl : 0 ≤ l) : sector p (f l) := by
    apply sector_cpow_neg hp hp₁
    rw [re_stableDenominator_at_real, show (w ^ ((p⁻¹ : ℝ) : ℂ)).re = 0 from huRe, mul_zero]
  have hnonneg : ∀ᵐ l ∂μ, 0 ≤ g l := by
    filter_upwards [ae_nonneg_positiveStableMeasure hp hp₁] with l hl
    have h := ((sector_iff_abs_im_le hp hp₁ (f l)).mp (hAB l hl)).2
    unfold g
    rcases hs with hs | hs
    · rw [hs, one_mul, sub_nonneg]
      exact (le_abs_self _).trans h
    · rw [hs, neg_one_mul, sub_nonneg]
      exact (neg_le_abs _).trans h
  let a := |E| / (s * u.im) + 1
  have ha : 0 < a := by dsimp [a]; linarith [div_nonneg (abs_nonneg E) hsU.le]
  have hsE : s * E ≤ |E| := by rcases hs with h | h <;> simp [h, le_abs_self, neg_le_abs]
  have hIoo : Ioo a (a + 1) ⊆ Function.support g := by
    intro l hl
    have hl₀ : 0 ≤ l := (ha.trans hl.1).le
    let v := stableDenominator p (E : ℂ) w l
    have hvRe : v.re = 0 := by
      change (stableDenominator p (E : ℂ) w l).re = 0
      rw [re_stableDenominator_at_real, show (w ^ ((p⁻¹ : ℝ) : ℂ)).re = 0 from huRe, mul_zero]
    have hvIm : v.im = -E + l * u.im := by
      simp [v, stableDenominator, u, neg_mul, Complex.add_im]
    have hvSign : 0 < s * v.im := by
      have hl' : |E| / (s * u.im) < l := by dsimp [a] at hl; linarith [hl.1]
      have hl'' := (div_lt_iff₀ hsU).mp hl'
      rw [hvIm]
      nlinarith [hsE]
    have hfSign : s * (f l).im < 0 :=
      (cpow_im_sign_on_imaginaryAxis hp hp₁ hvRe hs hvSign).2
    have hfRe : 0 ≤ (f l).re := sector_re_nonneg hp₁.le (hAB l hl₀)
    apply Function.mem_support.mpr
    exact (sub_pos.mpr (hfSign.trans_le (mul_nonneg hk.le hfRe))).ne'
  have hgPos : 0 < ∫ l, g l ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hnonneg hg).mpr
      ((positiveStableMeasure_Ioo_pos hp hp₁ ha.le (by linarith)).trans_le (measure_mono hIoo))
  have hfEq : (∫ l, f l ∂μ) = w :=
    (phi_eq_integral_stableDenominator_real hα hα₂ hw hw₀).symm.trans hfix
  have hReInt : Integrable (fun l => (f l).re) μ := hf.re
  have hImInt : Integrable (fun l => (f l).im) μ := hf.im
  have hReEq : (∫ l, (f l).re ∂μ) = (∫ l, f l ∂μ).re := integral_re hf
  have hImEq : (∫ l, (f l).im ∂μ) = (∫ l, f l ∂μ).im := integral_im hf
  unfold g at hgPos
  rw [integral_sub (hReInt.const_mul k) (hImInt.const_mul s), integral_const_mul, integral_const_mul,
    hReEq, hImEq, hfEq, hsw, hBoundary, sub_self] at hgPos
  exact (lt_irrefl 0) hgPos

/-- `SmallE`: uniqueness among nonzero fixed points in the sector on the real axis. -/
theorem phi_sector_fixedPoint_real_unique {α E : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    {w₀ w₁ : ℂ} (hw₀ : sector (α / 2) w₀) (hw₁ : sector (α / 2) w₁)
    (hw₀ne : w₀ ≠ 0) (hw₁ne : w₁ ≠ 0)
    (hfix₀ : phi α (E : ℂ) w₀ = w₀) (hfix₁ : phi α (E : ℂ) w₁ = w₁) : w₀ = w₁ := by
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  refine sectorInterior_fixedPoint_unique hp hp₁ (fun _ hw => sectorInterior_phi_of_real hα hα₂ hw)
    (fun _ hw => (hasDerivAt_phi_of_nonneg hα hα₂ (by simp) hw.1).differentiableAt) ?_
    (sectorInterior_of_real_fixedPoint hα hα₂ hw₀ hw₀ne hfix₀)
    (sectorInterior_of_real_fixedPoint hα hα₂ hw₁ hw₁ne hfix₁) hfix₀ hfix₁
  obtain ⟨C, hC, hBound⟩ := norm_integral_stableDenominator_inversePower_le hp hp₁
  let W : ℂ := ((C + 1 : ℝ) : ℂ)
  have hRpos : 0 < C + 1 := by linarith
  have hW : sectorInterior (α / 2) W := by
    refine ⟨hRpos, ?_⟩
    change |(((C + 1 : ℝ) : ℂ)).arg| < _
    rw [Complex.arg_ofReal_of_nonneg hRpos.le, abs_zero]
    positivity
  have hW₀ : W ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
  refine ⟨W, hW, fun hEq => ?_⟩
  have h := hBound (E : ℂ) W hW₀
  rw [← phi_eq_integral_stableDenominator_real hα hα₂ (sectorInterior_sector hp.le hp₁.le hW) hW₀,
    hEq] at h
  change ‖((C + 1 : ℝ) : ℂ)‖ ≤ C / ‖((C + 1 : ℝ) : ℂ)‖ at h
  rw [Complex.norm_of_nonneg hRpos.le] at h
  linarith [h.trans (div_le_self hC.le (by linarith : 1 ≤ C + 1))]

end LevyProbe
