module

public import Gaussian.GOEShiftHeatProfileLocalization
import Gaussian.GOECDFTestTransfer
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The centered GOE primitive has zero semicircle mean and a quantitative finite-size mean bound. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal

namespace LevyProbe

theorem odd_cutoffShiftPrimitive_of_even {χ p : ℝ → ℝ}
    (hχ : Function.Even χ) (hp : Function.Even p) :
    Function.Odd (cutoffShiftPrimitive χ p) := by
  intro x
  have h := intervalIntegral.integral_comp_neg (fun y => χ y*p y) (a := 0) (b := x)
  have hχ' (y : ℝ) : χ (-y) = χ y := hχ y
  have hp' (y : ℝ) : p (-y) = p y := hp y
  simp only [hχ', hp', neg_zero] at h
  change (∫ y in 0..(-x), χ y*p y) = -(∫ y in 0..x, χ y*p y)
  rw [intervalIntegral.integral_symm (-x) 0, ← h]

/-- The physical cutoff preserves oddness of the primitive. -/
theorem odd_goeShiftHeatProfileTest {time density cutoff : ℝ≥0}
    (ht : 0 < time) (hρ : 0 < density) (hc : 0 < cutoff) (r : ℝ) :
    Function.Odd (goeShiftHeatProfileTest time density cutoff r) := by
  intro x
  let ρ := (density : ℝ)
  let p := truncatedCauchyLabelDensity time density cutoff
  let χ := scaledShiftCutoff r
  let θ := scaledShiftCutoff (3*ρ)
  have h := odd_cutoffShiftPrimitive_of_even (even_scaledShiftCutoff r)
    (even_truncatedCauchyLabelDensity ht hρ hc)
  change θ (ρ*(-x))*cutoffShiftPrimitive χ p (ρ*(-x)) = -(θ (ρ*x)*cutoffShiftPrimitive χ p (ρ*x))
  have hθ (y : ℝ) : θ (-y) = θ y := even_scaledShiftCutoff (3*ρ) y
  have hG (y : ℝ) : cutoffShiftPrimitive χ p (-y) = -cutoffShiftPrimitive χ p y := h y
  rw [mul_neg, hθ, hG, mul_neg]

theorem abs_goeShiftHeatProfileTest_le_one {time density cutoff : ℝ≥0}
    (ht : 0 < time) (hρ : 0 < density) (hc : 0 < cutoff) (r x : ℝ) :
    |goeShiftHeatProfileTest time density cutoff r x| ≤ 1 := by
  let ρ := (density : ℝ)
  let χ := scaledShiftCutoff r
  let p := truncatedCauchyLabelDensity time density cutoff
  have hχ := contDiff_scaledShiftCutoff r
  obtain ⟨hp₀, hp, hpMass⟩ := truncatedCauchyLabelDensity_mass ht hρ hc
  have h := abs_cutoffShiftPrimitive_le_integral_profile hχ.continuous.measurable
    (scaledShiftCutoff_mem_Icc r) hp hp₀ (ρ*x)
  change |scaledShiftCutoff (3*ρ) (ρ*x)*cutoffShiftPrimitive χ p (ρ*x)| ≤ 1
  rw [abs_mul, abs_of_nonneg (scaledShiftCutoff_mem_Icc (3*ρ) (ρ*x)).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (scaledShiftCutoff_mem_Icc (3*ρ) (ρ*x)).2).trans
    (h.trans_eq hpMass)

theorem integral_goeSemicircleMeasure_eq_zero_of_odd {f : ℝ → ℝ}
    (hf : Function.Odd f) : (∫ x, f x ∂goeSemicircleMeasure) = 0 := by
  rw [integral_goeSemicircleMeasure]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding (fun x => semicircleDensity x • f x)
  have h' : (∫ x, -(semicircleDensity x • f x)) = ∫ x, semicircleDensity x • f x := by
    have hf' (x : ℝ) : f (-x) = -f x := hf x
    simpa only [semicircleDensity, neg_sq, hf', smul_neg] using h
  rw [integral_neg] at h'
  linarith only [h']

/-- A real compact test can use the CDF transfer by embedding it in the complex field. -/
theorem abs_integral_sub_le_of_uniform_cdf_discrepancy
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    {a : ℝ} (ha : ∀ x, |μ.real (Iic x)-ν.real (Iic x)| ≤ a) :
    |(∫ x, f x ∂μ)-(∫ x, f x ∂ν)| ≤ a*(∫ x, |deriv f x|) := by
  have hD : Integrable (deriv f) := hf.continuous_deriv le_rfl |>.integrable_of_hasCompactSupport hfs.deriv
  have hTail (x : ℝ) : (f x : ℂ) = -(∫ t in Ici x, Complex.ofReal (deriv f t)) := by
    rw [integral_complex_ofReal, integral_Ici_eq_integral_Ioi, hfs.integral_Ioi_deriv_eq hf,
      Complex.ofReal_neg, neg_neg]
  have h := norm_integral_sub_le_of_uniform_cdf_discrepancy (g := fun x => (f x : ℂ))
    (D := fun x => Complex.ofReal (deriv f x)) hD.ofReal hTail ha
  have hNorm (x : ℝ) : ‖Complex.ofReal (deriv f x)‖ = |deriv f x| := by simp
  simpa only [integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hNorm] using h

/-- The odd-test mean bound accepts any lower-bounded positive heat time. -/
theorem eventually_abs_integral_goe_heatProfile_le_power_of_time_lower
    {q α c : ℝ} (hc : 0 < c) (hα : 0 < α) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^(64*q-1) ≤ (time n : ℝ) ∧ (time n : ℝ) ≤ 1 ∧
      time n ≤ cutoff n ∧ (time n : ℝ) ≤ r n ∧ 2*r n < (density : ℝ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      |∫ w, shiftSpectralStatistic (goeShiftHeatProfileTest (time n) density (cutoff n) (r n)) w ∂goe n| ≤
        C*(n : ℝ)^α := by
  obtain ⟨M,hM,hBounds⟩ := exists_goeShiftHeatProfileTest_family_bounds_of_time_lower hc hρ time cutoff r hScale
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [hBounds,hScale,eventually_exists_goe_empiricalSpectralMeasure_CDF_discrepancy_le hα 2,
    eventually_gt_atTop (0:ℕ)] with n hF hScale hCDF hn
  obtain ⟨hf,hfs,_,_,_,hL₁,_,_⟩ := hF
  obtain ⟨G,hG,hBad,hCDF⟩ := hCDF
  let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
  let S := shiftSpectralStatistic (n := n) f
  let N := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt hn)
  have htR : 0 < (time n : ℝ) := (mul_pos hc (Real.rpow_pos_of_pos hN _)).trans_le hScale.1
  have ht : 0 < time n := htR
  have hc := ht.trans_le hScale.2.2.1
  have hSup := abs_goeShiftHeatProfileTest_le_one ht hρ hc (r n)
  have hGlobal (w : UpperEntries n) : |S w| ≤ N := by
    simpa only [mul_one] using abs_shiftSpectralStatistic_le hSup w
  have hZero := integral_goeSemicircleMeasure_eq_zero_of_odd
    (odd_goeShiftHeatProfileTest ht hρ hc (r n))
  have hGood (w : UpperEntries n) (hw : w ∈ G) : |S w| ≤ M*N^α := by
    let _ : NeZero n := ⟨hn.ne'⟩
    have h := abs_integral_sub_le_of_uniform_cdf_discrepancy (μ := empiricalSpectralMeasure w)
      (ν := goeSemicircleMeasure) (hf.of_le (by norm_num)) hfs
      (fun x => by rw [goeSemicircleMeasure_real_Iic]; exact (hCDF w hw x).2)
    rw [hZero, sub_zero, integral_empiricalSpectralMeasure, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hN.le)] at h
    have h' := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hL₁
      (Real.rpow_nonneg hN.le _))) hN.le
    change N*(N⁻¹*|S w|) ≤ N*(N^(α-1)*M) at h'
    have hPower : N*N^(α-1) = N^α := by
      calc
        _ = N^(1:ℝ)*N^(α-1) := by rw [Real.rpow_one]
        _ = N^α := by rw [← Real.rpow_add hN, show 1+(α-1)=α by ring]
    rw [← mul_assoc N N⁻¹, mul_inv_cancel₀ hN.ne', one_mul, ← mul_assoc N (N^(α-1)), hPower, mul_comm (N^α)] at h'
    exact h'
  have hM' : 0 ≤ M*N^α := mul_nonneg hM (Real.rpow_nonneg hN.le _)
  have hBound := integral_le_of_nonneg_of_good_event (μ := goe n) (g := fun w => |S w|)
    ((measurable_shiftSpectralStatistic hf.continuous.measurable).abs) (fun w => abs_nonneg (S w))
    hG hM' hGood hGlobal
  have hBad' : N*(goe n).real Gᶜ ≤ N^α := by
    refine (mul_le_mul_of_nonneg_left hBad hN.le).trans ?_
    calc
      _ = N^((1:ℝ)+(-2)) := by rw [Real.rpow_add hN, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hα])
  have hTriangle : |∫ w, S w ∂goe n| ≤ ∫ w, |S w| ∂goe n := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := goe n) (f := S))
  change |∫ w, S w ∂goe n| ≤ (M+1)*N^α
  calc
    _ ≤ M*N^α+N*(goe n).real Gᶜ := hTriangle.trans hBound
    _ ≤ M*N^α+N^α := add_le_add le_rfl hBad'
    _ = _ := by ring

/-- At any positive power, GOE global discrepancy bounds the mean of the odd heat test. -/
theorem eventually_abs_integral_goe_heatProfile_le_power
    {q α : ℝ} (hq' : q < 1/128) (hα : 0 < α) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (time n : ℝ) = (n : ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ (time n : ℝ) ≤ r n ∧ 2*r n < (density : ℝ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      |∫ w, shiftSpectralStatistic (goeShiftHeatProfileTest (time n) density (cutoff n) (r n)) w ∂goe n| ≤
        C*(n : ℝ)^α := by
  exact eventually_abs_integral_goe_heatProfile_le_power_of_time_lower
    (show (0:ℝ)<1 by norm_num) hα hρ time cutoff r
    (eventually_goeShiftHeatProfileScale_of_exact_time hq' time cutoff r hScale)

end LevyProbe
