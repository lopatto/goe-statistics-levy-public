module

public import Gaussian.GOEShiftHeightPowerRates
public import Gaussian.ShiftCharacteristicLaw

/-! Gaussian approximation for the actual mesoscopic GOE statistic. -/

@[expose] public section

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ContDiff Interval NNReal

namespace LevyProbe

theorem goeShiftCharacteristicVariance_nonneg (f : ℝ → ℝ) :
    0 ≤ goeShiftCharacteristicVariance f := by
  unfold goeShiftCharacteristicVariance
  apply mul_nonneg (by positivity)
  unfold goeShiftDifferenceEnergy
  apply setIntegral_nonneg measurableSet_Ioo
  intro x hx
  apply setIntegral_nonneg measurableSet_Ioo
  intro y hy
  exact mul_nonneg (zero_le_one.trans (one_le_goeShiftVarianceWeight hx hy)) (sq_nonneg _)

/-- Exact Gaussian variance as a nonnegative real parameter. -/
def goeShiftGaussianVariance (f : ℝ → ℝ) : ℝ≥0 :=
  ⟨goeShiftCharacteristicVariance f, goeShiftCharacteristicVariance_nonneg f⟩

/-- With the quantitative GOE count event and compact smooth test norms,
the actual centered characteristic function is close to the Gaussian
with the exact GOE variance. -/
theorem norm_charFun_goe_centeredShift_sub_gaussianReal_le_power
    {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) (hq' : q < 1/128)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hp : (goe n).real Gᶜ ≤ (n : ℝ)^(-10:ℝ))
    (hδ : ∀ w ∈ G, ∀ u : ℝ,
      |(empiricalSpectralMeasure w).real (Iic u) - goeSemicircleMeasure.real (Iic u)|
        ≤ (n : ℝ)^(q-1))
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {C₁ M : ℝ} (hM : 0 ≤ M) (hC₁ : ∀ x, |deriv f x| ≤ C₁)
    (hC₁P : C₁ ≤ M*(n : ℝ)^(1-64*q))
    (hL₀ : (∫ x, |f x|) ≤ M) (hL₁ : (∫ x, |deriv f x|) ≤ M)
    (hL₂ : (∫ x, |deriv (deriv f) x|) ≤ M*(n : ℝ)^(1-64*q))
    {a b e : ℝ} (hab : a ≤ b)
    (hfoff : ∀ x ∉ Icc a b, f x = 0)
    (ha : deriv f a = 0) (hb : deriv f b = 0)
    (hflat : ∀ y ∈ Ioo (-e) e, χ y = 1) (heven : ∀ y, χ (-y) = χ y)
    (hEdge₁ : ∀ x, deriv f x ≠ 0 → 1 ≤ |x-2| ∧ 1 ≤ |x+2|)
    (hEdge₂ : ∀ x, deriv (deriv f) x ≠ 0 → 1 ≤ |x-2| ∧ 1 ≤ |x+2|)
    {s : ℝ} (hs : |s| ≤ (n : ℝ)^q) :
    let r := (n : ℝ)^(32*q-1)
    let H := (n : ℝ)^(-q)
    r < e →
    (∀ y ∉ Icc (-H) H, χ y = 0) → χ H = 0 →
    (∀ y ∈ Icc r H, |χ y| ≤ 1) →
    (∀ y ∈ Icc r H, deriv χ y ≠ 0 → H/2 ≤ y) →
    (∫ y in r..H, |deriv χ y|) ≤ M →
    ‖charFun ((goe n).map (centeredShiftSpectralStatistic (goe n) f)) s -
      charFun (gaussianReal 0 (goeShiftGaussianVariance f)) s‖ ≤
      (2*Real.pi)⁻¹ * goeShiftHeightRateConstant q M * (n : ℝ)^(-3*q) := by
  intro r H hre hχoff hχH hχ₁ hχband hχP
  let N := (n : ℝ)
  let δ := N^(q-1)
  let p := (goe n).real Gᶜ
  let μ := (goe n).map (centeredShiftSpectralStatistic (goe n) f)
  let T := ∫ y in r..H, |deriv χ y|
  let ε := (2*Real.pi)⁻¹ * goeShiftHeightRateConstant q M * N^(-4*q)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt hn)
  have hr : 0 < r := Real.rpow_pos_of_pos hN _
  have hrH : r ≤ H := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hq'])
  have hδ₀ : 0 ≤ δ := Real.rpow_nonneg hN.le _
  have hp₀ : 0 ≤ p := ENNReal.toReal_nonneg
  have hT : 0 ≤ T := intervalIntegral.integral_nonneg hrH (fun _ _ => abs_nonneg _)
  have hC₁₀ : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hε : 0 ≤ ε := by
    have hRate := goeShiftHeightRateConstant_nonneg hq.le hM
    dsimp only [ε]
    positivity
  have hBound (u : ℝ) (hu : u ∈ Icc (-(N^q)) (N^q)) :
      ‖deriv (charFun μ) u + ((goeShiftGaussianVariance f : ℝ)*u) • charFun μ u‖ ≤ ε := by
    have h := norm_deriv_charFun_goe_centeredShift_add_variance_le_fullHeight
      hn hG hδ₀ hδ hf hχ hfs hχs hC₁ hab hr hrH zero_lt_one hre hfoff hχoff
      ha hb hχH hflat heven hχ₁ hχband hEdge₁ hEdge₂ u
    have hRate := goeShiftFullHeightErrorEnvelope_le_power hn hq hq' hM hp₀ hp hC₁₀ hC₁P
      (abs_le.mpr hu) hL₀ hL₁ hL₂ hT hχP
    exact h.trans ((mul_le_mul_of_nonneg_left hRate
      (show 0 ≤ (2*Real.pi)⁻¹ by positivity)).trans_eq (by dsimp only [ε]; ring))
  have hMoment : MemLp (id : ℝ → ℝ) 1 μ := by
    have hF : Measurable (centeredShiftSpectralStatistic (goe n) f) :=
      (measurable_shiftSpectralStatistic hf.continuous.measurable).sub_const _
    obtain ⟨D, hD⟩ := hfs.exists_bound_of_continuous hf.continuous
    have hD' (x : ℝ) : |f x| ≤ D := by simpa only [Real.norm_eq_abs] using hD x
    have hI := integrable_shiftSpectralStatistic_of_bounded (μ := goe n) hf.continuous.measurable hD'
    have hI' : Integrable (centeredShiftSpectralStatistic (goe n) f) (goe n) :=
      hI.sub (integrable_const _)
    exact memLp_one_iff_integrable.mpr
      ((integrable_map_measure measurable_id.aestronglyMeasurable hF.aemeasurable).mpr hI')
  letI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hChar := norm_charFun_sub_gaussianReal_le_of_deriv_error hMoment
    (goeShiftGaussianVariance f) hBound hs
  refine hChar.trans ((mul_le_mul_of_nonneg_right hs hε).trans_eq ?_)
  dsimp only [ε]
  rw [show N^q*((2*Real.pi)⁻¹*goeShiftHeightRateConstant q M*N^(-4*q)) =
    (2*Real.pi)⁻¹*goeShiftHeightRateConstant q M*(N^q*N^(-4*q)) by ring,
    ← Real.rpow_add hN, show q+(-4*q)=-3*q by ring]

/-- The uncentered GOE statistic has the same characteristic error against
the Gaussian whose mean is the actual finite expectation. -/
theorem norm_charFun_goe_shift_sub_gaussianReal_eq_centered
    (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    let μ := goe n
    let m := ∫ w, shiftSpectralStatistic f w ∂μ
    ‖charFun (μ.map (shiftSpectralStatistic f)) s -
      charFun (gaussianReal m (goeShiftGaussianVariance f)) s‖ =
      ‖charFun (μ.map (centeredShiftSpectralStatistic μ f)) s -
        charFun (gaussianReal 0 (goeShiftGaussianVariance f)) s‖ := by
  intro μ m
  let R := centeredShiftSpectralStatistic μ f
  have hR : Measurable R := (measurable_shiftSpectralStatistic hf).sub_const _
  have hMap : (μ.map R).map (fun x => x+m) = μ.map (shiftSpectralStatistic f) := by
    have hM : Measurable (fun x : ℝ => x+m) := measurable_id.add_const m
    rw [Measure.map_map hM hR]
    congr 1
    funext x
    simp [R, centeredShiftSpectralStatistic, Function.comp_def, m]
  rw [← hMap]
  exact norm_charFun_translate_sub_gaussianReal_eq (μ.map R) (goeShiftGaussianVariance f) m s

end LevyProbe
