module

public import Gaussian.GOECharacteristicDiscrepancyInputs
public import Gaussian.GOECharacteristicCovarianceReflect
public import Gaussian.GOEShiftComplexLoop

/-! The actual GOE characteristic covariance error from the global count law. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

namespace LevyProbe

/-- The coefficient of the inverse squared height in the loop error. -/
def goeShiftLoopQuadraticErrorCoefficient (n : ℕ) (δ p : ℝ)
    (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (n : ℝ) * (2*(δ*Real.pi)^2 + 8*p) + 4*Real.pi*δ + 4*p +
    2 * |s| * δ * (∫ x, |deriv f x|)

/-- The coefficient of the inverse height in the loop error. -/
def goeShiftLoopLinearErrorCoefficient (δ p : ℝ)
    (f : ℝ → ℝ) (C₁ s : ℝ) : ℝ :=
  2 * |s| * (δ * (∫ x, |deriv (deriv f) x|) + 2*C₁*p)

/-- Actual unnormalized GOE covariance error at positive height, in terms of
the normalized CDF discrepancy and the exceptional probability. -/
theorem norm_goeShiftCharacteristicComplexResidual_le_of_pos
    {n : ℕ} (hn : 0 < n) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ w ∈ G, ∀ u : ℝ,
      |(empiricalSpectralMeasure w).real (Iic u) - goeSemicircleMeasure.real (Iic u)| ≤ δ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    {C₁ : ℝ} (hC₁ : ∀ x, |deriv f x| ≤ C₁)
    (s E : ℝ) {η : ℝ} (hη : 0 < η) :
    let p := (goe n).real Gᶜ
    let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
    ‖goeShiftCharacteristicComplexResidual n f s z‖ ≤
      ‖z+2*goeSemicircleStieltjes E η‖⁻¹ *
        (goeShiftLoopQuadraticErrorCoefficient n δ p f s * η⁻¹^2 +
          goeShiftLoopLinearErrorCoefficient δ p f C₁ s * η⁻¹) := by
  intro p z
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2
  obtain ⟨C₂, hC₂⟩ := hfs.deriv.deriv.exists_bound_of_continuous hf'.continuous_deriv_one
  have hC₂' (x : ℝ) : |deriv (deriv f) x| ≤ C₂ := by simpa only [Real.norm_eq_abs] using hC₂ x
  have hInput := goe_characteristic_discrepancy_inputs hn hG hδ₀ hδ hf hfs hC₁ E hη.ne'
  have hBound := norm_shiftResolventCovariance_spectralPhase_sub_main_le hn hf hC₁ hC₂'
    E hη s (goeSemicircleStieltjes_quadratic E hη.ne')
    (goeSemicircleStieltjes_slope_ne_zero E hη.ne') hInput.2.1 hInput.2.2.1 hInput.2.2.2
  rw [goeShiftCharacteristicComplexResidual_eq_height n hf.continuous.measurable s E hη.ne']
  refine hBound.trans_eq ?_
  simp only [abs_of_pos hη, goeShiftLoopQuadraticErrorCoefficient, goeShiftLoopLinearErrorCoefficient]
  dsimp only [z, p]
  have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn₀]
  ring

theorem goeSemicircleWeightedStieltjes_neg_height (f : ℝ → ℝ) (E η : ℝ) :
    goeSemicircleWeightedStieltjes f E (-η) = conj (goeSemicircleWeightedStieltjes f E η) := by
  unfold goeSemicircleWeightedStieltjes
  rw [← integral_conj]
  simp only [helfferScalarResolvent_neg_height, map_mul, Complex.conj_ofReal]

/-- The actual error envelope holds at either sign of height and retains the
distance-dependent semicircle slope. -/
theorem norm_goeShiftCharacteristicComplexResidual_le
    {n : ℕ} (hn : 0 < n) {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ w ∈ G, ∀ u : ℝ,
      |(empiricalSpectralMeasure w).real (Iic u) - goeSemicircleMeasure.real (Iic u)| ≤ δ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    {C₁ : ℝ} (hC₁ : ∀ x, |deriv f x| ≤ C₁)
    (s E : ℝ) {η : ℝ} (hη : η ≠ 0) :
    let p := (goe n).real Gᶜ
    let z : ℂ := (E : ℂ)+(η : ℂ)*Complex.I
    ‖goeShiftCharacteristicComplexResidual n f s z‖ ≤
      ‖z+2*goeSemicircleStieltjes E η‖⁻¹ *
        (goeShiftLoopQuadraticErrorCoefficient n δ p f s * |η|⁻¹^2 +
          goeShiftLoopLinearErrorCoefficient δ p f C₁ s * |η|⁻¹) := by
  intro p z
  rcases lt_or_gt_of_ne hη with hnη | hpη
  · let y := -η
    have hy : 0 < y := neg_pos.mpr hnη
    have hEq : η = -y := by simp [y]
    have hAb : |η| = y := abs_of_neg hnη
    let b := (E : ℂ)+(y : ℂ)*Complex.I+2*goeSemicircleStieltjes E y
    let q := goeSemicircleWeightedStieltjes f E y
    have hb : (E : ℂ)+((-y : ℝ) : ℂ)*Complex.I+2*goeSemicircleStieltjes E (-y) = conj b := by
      simp only [b, goeSemicircleStieltjes_neg_height, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_neg, map_ofNat, mul_neg, neg_mul]
    have hR := norm_shiftResolventCovariance_spectralPhase_sub_main_neg_height
      (goe n) f E y s b q
    have hup := norm_goeShiftCharacteristicComplexResidual_le_of_pos
      hn hG hδ₀ hδ hf hfs hC₁ (-s) E hy
    dsimp only [z]
    rw [goeShiftCharacteristicComplexResidual_eq_height n hf.continuous.measurable s E hη,
      hAb, hEq, hb, goeSemicircleWeightedStieltjes_neg_height, hR, Complex.norm_conj]
    dsimp only at hup
    rw [goeShiftCharacteristicComplexResidual_eq_height n hf.continuous.measurable (-s) E hy.ne'] at hup
    simpa only [q, b, abs_neg, goeShiftLoopQuadraticErrorCoefficient,
      goeShiftLoopLinearErrorCoefficient] using hup
  · rw [abs_of_pos hpη]
    exact norm_goeShiftCharacteristicComplexResidual_le_of_pos hn hG hδ₀ hδ hf hfs hC₁ s E hpη

end LevyProbe
