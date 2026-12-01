module

public import Gaussian.GOEShiftCovarianceCDFError
public import Gaussian.GOEShiftGlobalSlope
public import Gaussian.GOEShiftBulkResponse
public import Gaussian.ShiftHelfferSmallStrip

/-! The actual real-axis strip error in the GOE characteristic equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LevyProbe

/-- The unnormalized resolvent covariance remains controlled close to the
real axis by the first CDF discrepancy moment. -/
theorem norm_shiftResolventCovariance_goe_spectralPhase_le_cdf
    {n : ℕ} (hn : 0 < n) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ w ∈ G, ∀ u : ℝ,
      |(empiricalSpectralMeasure w).real (Iic u) - goeSemicircleMeasure.real (Iic u)| ≤ δ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    {C₁ : ℝ} (hC₁ : ∀ x, |deriv f x| ≤ C₁)
    (s E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    |η| * ‖shiftResolventCovariance (goe n) (shiftSpectralPhase (goe n) f s) E η‖ ≤
      2 * (n : ℝ) * (δ * Real.pi + 2*(goe n).real Gᶜ) := by
  let W := shiftSpectralPhase (goe n) f s
  let X (w : UpperEntries n) := traceResolvent w E η
  let m := goeSemicircleStieltjes E η
  have hW := measurable_shiftSpectralPhase (goe n) hf.continuous.measurable s
  have hWb (w : UpperEntries n) : ‖W w‖ ≤ 1 := (norm_shiftSpectralPhase (goe n) f s w).le
  letI : NeZero n := ⟨hn.ne'⟩
  have hXb (w : UpperEntries n) : ‖X w‖ ≤ |η|⁻¹ := by
    change ‖traceResolvent w E η‖ ≤ _
    rw [traceResolvent_eq_integral_empiricalPole]
    simpa using (norm_integral_le_of_norm_le_const (μ := empiricalSpectralMeasure w)
      (C := |η|⁻¹) (ae_of_all _ fun x => norm_helfferScalarResolvent_le_inv_height x E hη))
  have hXI : Integrable X (goe n) :=
    (integrable_const |η|⁻¹).mono' (measurable_traceResolvent_of_spectral n E η).aestronglyMeasurable
      (ae_of_all _ hXb)
  have hX' : Integrable (fun w => X w-m) (goe n) := hXI.sub (integrable_const _)
  have hC := norm_complexBilinearCovariance_le hX' hWb
  rw [complexBilinearCovariance_sub_const_right hXI hW hWb] at hC
  have hM := (goe_characteristic_discrepancy_inputs hn hG hδ₀ hδ hf hfs hC₁ E hη).1
  change ‖complexBilinearCovariance (goe n) W X‖ ≤
    2 * ∫ w, ‖X w - m‖ ∂goe n at hC
  rw [shiftResolventCovariance_eq_nat_mul_complexBilinearCovariance hn, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (hC.trans (mul_le_mul_of_nonneg_left hM zero_le_two)) (Nat.cast_nonneg _))
    (abs_nonneg _)).trans_eq ?_
  field_simp [(abs_pos.mpr hη).ne']

private theorem abs_height_mul_sqrt_pi_div_eq {η : ℝ} (hη : η ≠ 0) :
    |η| * Real.sqrt (Real.pi / |η|) = Real.sqrt (Real.pi * |η|) := by
  calc
    _ = Real.sqrt (|η|^2) * Real.sqrt (Real.pi / |η|) := by rw [Real.sqrt_sq_eq_abs, abs_abs]
    _ = Real.sqrt (|η|^2 * (Real.pi / |η|)) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = _ := by congr 1; field_simp [(abs_pos.mpr hη).ne']

/-- Multiplying the characteristic remainder by the small height removes
the singularity of the CDF term. The deterministic response is bounded
uniformly on the support of the second derivative. -/
theorem abs_height_mul_norm_goeShiftCharacteristicComplexResidual_le
    {n : ℕ} (hn : 0 < n) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ w ∈ G, ∀ u : ℝ,
      |(empiricalSpectralMeasure w).real (Iic u) - goeSemicircleMeasure.real (Iic u)| ≤ δ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    {C₁ : ℝ} (hC₁ : ∀ x, |deriv f x| ≤ C₁)
    (s E : ℝ) {η r d : ℝ} (hη : η ≠ 0) (hr : |η| ≤ r)
    (hd : 0 < d) (hdL : d ≤ |E-2|) (hdR : d ≤ |E+2|) :
    |η| * ‖goeShiftCharacteristicComplexResidual n f s ((E : ℂ)+(η : ℂ)*Complex.I)‖ ≤
      2 * (n : ℝ) * (δ*Real.pi + 2*(goe n).real Gᶜ) +
        (2*|s|)*d⁻¹ * (Real.pi⁻¹ * Real.sqrt (C₁ * ∫ x, |deriv f x|) *
          Real.sqrt (Real.pi*r)) := by
  let μ := goe n
  let W := shiftSpectralPhase μ f s
  let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f))
  let b := (E : ℂ)+(η : ℂ)*Complex.I+2*goeSemicircleStieltjes E η
  let q := goeSemicircleWeightedStieltjes f E η
  let a := ((2*Complex.I*(s : ℂ))/b) * ψ s * q
  let P := Real.pi⁻¹ * Real.sqrt (C₁ * ∫ x, |deriv f x|)
  have hΨ : ‖ψ s‖ ≤ 1 := by
    change ‖charFun (μ.map (centeredShiftSpectralStatistic μ f)) s‖ ≤ 1
    rw [← integral_shiftSpectralPhase_eq_charFun μ hf.continuous.measurable s]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (f := W) (C := 1)
      (ae_of_all _ fun w => (norm_shiftSpectralPhase μ f s w).le))
  have hB : ‖b‖⁻¹ ≤ d⁻¹ :=
    inv_anti₀ hd (le_norm_goeSemicircleSlope_of_edge_separation E hη hd.le hdL hdR)
  have hQ : |η| * ‖q‖ ≤ P * Real.sqrt (Real.pi*r) := by
    have hQ' := norm_goeSemicircleWeightedStieltjes_le_sqrt
      (hf.of_le (by norm_num)) hfs hC₁ E hη
    calc
      _ ≤ |η| * (P * Real.sqrt (Real.pi/|η|)) :=
        mul_le_mul_of_nonneg_left hQ' (abs_nonneg _)
      _ = P * Real.sqrt (Real.pi * |η|) := by
        rw [mul_comm |η|, mul_assoc, mul_comm (Real.sqrt _), abs_height_mul_sqrt_pi_div_eq hη]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr Real.pi_pos.le)) (by positivity)
  have hA : |η| * ‖a‖ ≤ (2*|s|)*d⁻¹ * (P*Real.sqrt (Real.pi*r)) := by
    change |η| * ‖((2*Complex.I*(s : ℂ))/b) * ψ s * q‖ ≤ _
    simp only [norm_mul, norm_inv, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat, mul_one, div_eq_mul_inv]
    calc
      _ = ((2*|s|)*‖b‖⁻¹*‖ψ s‖) * (|η| *‖q‖) := by ring
      _ ≤ ((2*|s|)*d⁻¹*1) * (P*Real.sqrt (Real.pi*r)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hΨ
          (norm_nonneg _) (by positivity)) hQ (by positivity) (by positivity)
      _ = _ := by rw [mul_one]
  rw [goeShiftCharacteristicComplexResidual_eq_height n hf.continuous.measurable s E hη]
  change |η| * ‖shiftResolventCovariance μ W E η - a‖ ≤ _
  calc
    _ ≤ |η| * ‖shiftResolventCovariance μ W E η‖ + |η| *‖a‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
    _ ≤ _ := add_le_add
      (norm_shiftResolventCovariance_goe_spectralPhase_le_cdf hn hG hδ₀ hδ hf hfs hC₁ s E hη)
      hA

/-- Below the height cutoff, the GOE contribution is bounded by the
first CDF moment and the square-root bound for the response. -/
theorem norm_integral_goeShiftCharacteristicComplexResidual_smallStrip_le
    {n : ℕ} (hn : 0 < n) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ w ∈ G, ∀ u : ℝ,
      |(empiricalSpectralMeasure w).real (Iic u) - goeSemicircleMeasure.real (Iic u)| ≤ δ)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    {C₁ : ℝ} (hC₁ : ∀ x, |deriv f x| ≤ C₁)
    {e r d : ℝ} (hr : 0 ≤ r) (hre : r < e) (hd : 0 < d)
    (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1)
    (hEdge : ∀ x, deriv (deriv f) x ≠ 0 → d ≤ |x-2| ∧ d ≤ |x+2|)
    (s : ℝ) :
    let S : Set (ℝ × ℝ) := {p | |p.2| ≤ r}
    let K := 2 * (n : ℝ) * (δ*Real.pi + 2*(goe n).real Gᶜ) +
      (2*|s|)*d⁻¹ * (Real.pi⁻¹ * Real.sqrt (C₁ * ∫ x, |deriv f x|) *
        Real.sqrt (Real.pi*r))
    ‖∫ p in S, helfferDbarTwice f χ p.1 p.2 *
        goeShiftCharacteristicComplexResidual n f s ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)‖ ≤
      2*r*(∫ x, |deriv (deriv f) x|)*K := by
  intro S K
  let Q (p : ℝ × ℝ) := goeShiftCharacteristicComplexResidual n f s
    ((p.1 : ℂ)+(p.2 : ℂ)*Complex.I)
  let R (p : ℝ × ℝ) := if deriv (deriv f) p.1 = 0 then 0 else Q p
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  have hL₂ : Integrable (fun x => |deriv (deriv f) x|) :=
    hf'.continuous_deriv_one.abs.integrable_of_hasCompactSupport (hfs.deriv.deriv.comp_left abs_zero)
  have hS : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const
  have hEq : (∫ p in S, helfferDbarTwice f χ p.1 p.2 * Q p) =
      ∫ p in S, helfferDbarTwice f χ p.1 p.2 * R p := by
    apply setIntegral_congr_fun hS
    intro p hp
    by_cases h : deriv (deriv f) p.1 = 0
    · have hχ' : deriv χ p.2 = 0 := deriv_helfferCutoff_eq_zero hflat
        ((show |p.2| ≤ r from hp).trans_lt hre)
      simp only [R, h, ite_true, helfferDbarTwice, hχ', Complex.ofReal_zero, mul_zero,
        zero_mul, add_zero]
    · simp only [R, h, ite_false]
  have hB (p : ℝ × ℝ) (hp : |p.2| ≤ r) : ‖(p.2 : ℂ) * R p‖ ≤ K := by
    by_cases h : deriv (deriv f) p.1 = 0
    · simpa only [R,h,ite_true,mul_zero,norm_zero] using hK₀
    by_cases hy : p.2 = 0
    · simpa only [hy,Complex.ofReal_zero,zero_mul,norm_zero] using hK₀
    dsimp only [R]
    rw [if_neg h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_height_mul_norm_goeShiftCharacteristicComplexResidual_le
      hn hG hδ₀ hδ hf hfs hC₁ s p.1 hy hp hd (hEdge _ h).1 (hEdge _ h).2
  have hI := norm_integral_helfferDbarTwice_mul_smallStrip_le
    (K := fun _ => K) (δ := fun _ => r) measurable_const (fun _ => hK₀)
    hf measurable_const (fun _ => hr) (fun _ => hre) hflat (hL₂.mul_const K) hB
  change ‖∫ p in S, helfferDbarTwice f χ p.1 p.2 * Q p‖ ≤ _
  rw [hEq]
  refine hI.trans_eq ?_
  rw [integral_const_mul, integral_mul_const]
  ring

end LevyProbe
