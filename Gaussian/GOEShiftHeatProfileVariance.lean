module

public import Gaussian.GOEShiftHeatProfileApproximation
public import Gaussian.GOEShiftVarianceProfile

/-! The logarithmic GOE variance of the actual physical heat-profile test. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff NNReal

namespace LevyProbe

/-- The physical transition density has a single reciprocal-quadratic
envelope, with the normalization of the unit-mass law. -/
theorem exists_truncatedCauchyLebesgueDensity_le_time_profile {density : ℝ≥0}
    (hρ : 0 < density) :
    ∃ C > 0, ∀ (time cutoff : ℝ≥0) (x : ℝ), 0 < time → time ≤ cutoff →
      truncatedCauchyLebesgueDensity time density cutoff x ≤
        C*(time : ℝ)/(x^2+(time : ℝ)^2) := by
  let ρ := (density : ℝ)
  have hρ₀ : 0 < ρ := hρ
  obtain ⟨D,hD,hBound⟩ := exists_truncatedCauchyLabelDensity_le_time_profile hρ
  let C := ρ*D*(1+(ρ^2)⁻¹)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro time cutoff x htime htc
  let t := (time : ℝ)
  have ht : 0 < t := htime
  have hPhys :
      truncatedCauchyLebesgueDensity time density cutoff x =
      ρ*truncatedCauchyLabelDensity time density cutoff (ρ*x) := by
    unfold truncatedCauchyLabelDensity
    change truncatedCauchyLebesgueDensity time density cutoff x =
      ρ*(ρ⁻¹*truncatedCauchyLebesgueDensity time density cutoff ((ρ*x)/ρ))
    rw [mul_div_cancel_left₀ x hρ₀.ne', ← mul_assoc, mul_inv_cancel₀ hρ₀.ne', one_mul]
  have hComp : x^2+t^2 ≤ (1+(ρ^2)⁻¹)*((ρ*x)^2+t^2) := by
    have h := show (1+(ρ^2)⁻¹)*((ρ*x)^2+t^2) = x^2+t^2+ρ^2*x^2+(ρ^2)⁻¹*t^2 by
      field_simp [hρ₀.ne']
      ring
    rw [h]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rw [hPhys]
  calc
    _ ≤ ρ*(D*t/((ρ*x)^2+t^2)) :=
      mul_le_mul_of_nonneg_left (hBound time cutoff (ρ*x) htime htc) hρ₀.le
    _ = (ρ*D*t)/((ρ*x)^2+t^2) := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity : 0 < (ρ*x)^2+t^2)
        (by positivity : 0 < x^2+t^2)).mpr
      have h := mul_le_mul_of_nonneg_left hComp (show 0 ≤ ρ*D*t by positivity)
      convert h using 1 <;> dsimp only [C] <;> ring

/-- The physical primitive before adding the far spectral cutoff. -/
def goeShiftRawHeatProfileTest (time density cutoff : ℝ≥0) (r : ℝ) : ℝ → ℝ :=
  cutoffShiftPrimitive (fun u => scaledShiftCutoff r ((density : ℝ)*u))
    (truncatedCauchyLebesgueDensity time density cutoff)

theorem goeShiftHeatProfileTest_eq_raw_of_abs_le_three
    {time density cutoff : ℝ≥0} (hρ : 0 < density) (r : ℝ) {x : ℝ} (hx : |x| ≤ 3) :
    goeShiftHeatProfileTest time density cutoff r x =
      goeShiftRawHeatProfileTest time density cutoff r x :=
  physicalShiftCutoffTest_labelDensity_eq_physical hρ (scaledShiftCutoff r) hx

/-- The same unit-mass profile bound yields the logarithmic lower and upper
GOE variances, with the exact real-ensemble factor. -/
theorem exists_goeShiftHeatProfileVariance_log_bounds {density : ℝ≥0} (hρ : 0 < density) :
    ∃ C > 0, ∀ (time cutoff : ℝ≥0), 0 < time → time ≤ cutoff → (time : ℝ) ≤ 2 →
      ∀ r > 0, 4*r ≤ (density : ℝ) →
        let ℓ := r/(density : ℝ)
        2*C*(time : ℝ)/ℓ ≤ 1/2 →
        let V := goeShiftCharacteristicVariance (goeShiftHeatProfileTest time density cutoff r)
        (1/(2*Real.pi^2)) * ((1/6:ℝ)^2 * Real.log (1/(2*ℓ))) ≤ V ∧
        V ≤ (1/(2*Real.pi^2)) * (4*(C+Real.log (2/(time : ℝ))) +
          128*(∫ x in Ioo (-2) 2, goeShiftVarianceEndpoint x)^2) := by
  obtain ⟨C,hC,hShape⟩ := exists_truncatedCauchyLebesgueDensity_le_time_profile hρ
  refine ⟨C,hC,?_⟩
  intro time cutoff ht htc ht₂ r hr hR ℓ hTail V
  let ρ := (density : ℝ)
  have hρ₀ : 0 < ρ := hρ
  let χ (x : ℝ) := scaledShiftCutoff r (ρ*x)
  let p := truncatedCauchyLebesgueDensity time density cutoff
  let A := ∫ x, χ x*p x
  have hc := ht.trans_le htc
  have hpC : Continuous p := (contDiff_truncatedCauchyLebesgueDensity ht hρ hc).continuous
  have hp₀ : ∀ x, 0 ≤ p x := (truncatedCauchyLebesgueDensity_spec ht hρ hc).1
  obtain ⟨hp,hpMass₀⟩ := truncatedCauchyLebesgueDensity_mass ht hρ hc
  have hpMass : (∫ x, p x) = 1 := hpMass₀
  have hχ : Continuous χ := (contDiff_scaledShiftCutoff r).continuous.comp (continuous_const.mul continuous_id)
  have hχRange (x : ℝ) : χ x ∈ Icc (0:ℝ) 1 := scaledShiftCutoff_mem_Icc r (ρ*x)
  have hℓ : 0 < ℓ := div_pos hr hρ₀
  have hℓ₁ : 2*ℓ ≤ 1 := by
    change 2*(r/ρ) ≤ 1
    rw [← mul_div_assoc]
    exact (div_le_one hρ₀).2 (by linarith only [hr,hR])
  have hCut (x : ℝ) (hx : x ∈ Icc (-ℓ) ℓ) : χ x = 1 := by
    apply scaledShiftCutoff_eq_one hr
    rw [abs_mul,abs_of_pos hρ₀]
    have hx' := abs_le.mpr hx
    change |x| ≤ r/ρ at hx'
    rw [mul_comm]
    exact (le_div_iff₀ hρ₀).1 hx'
  have hOff (x : ℝ) (hx : 1/2 ≤ |x|) : χ x = 0 := by
    apply scaledShiftCutoff_eq_zero hr
    rw [abs_mul, abs_of_pos hρ₀]
    calc
      _ ≤ ρ*(1/2) := by linarith only [hR]
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hρ₀.le
  have hA₀ : 0 ≤ A := integral_nonneg fun x => mul_nonneg (hχRange x).1 (hp₀ x)
  have hA : A ≤ 1 := by
    have hPoint (x : ℝ) : χ x*p x ≤ p x := mul_le_of_le_one_left (hp₀ x) (hχRange x).2
    have hI : Integrable (fun x => χ x*p x) := hp.mono'
      (hχ.mul hpC).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hχRange x).1 (hp₀ x))]
        exact hPoint x)
    exact (integral_mono hI hp hPoint).trans_eq hpMass
  have hV : V = goeShiftCharacteristicVariance (cutoffShiftPrimitive χ p) := by
    apply goeShiftCharacteristicVariance_eq_of_eqOn
    intro x hx
    exact goeShiftHeatProfileTest_eq_raw_of_abs_le_three hρ r
      (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
  have hE := cutoffShiftPrimitive_goeShiftDifferenceEnergy_log_bounds hχ hpC hp hχRange hp₀
    hC.le (show 0 < (time:ℝ) from ht) ht₂ hℓ hℓ₁
    (fun x => hShape time cutoff x ht htc) hCut hOff (by simpa only [hpMass] using hTail)
  rw [hV, goeShiftCharacteristicVariance]
  constructor
  · exact mul_le_mul_of_nonneg_left (by simpa only [hpMass] using hE.1) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hLog : 0 ≤ Real.log (2/(time:ℝ)) := Real.log_nonneg ((le_div_iff₀ (show 0 < (time:ℝ) from ht)).2
      (by simpa only [one_mul] using ht₂))
    have hAsq : A^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hA₀ hA 2
    have hCA : C*A ≤ C := mul_le_of_le_one_right hC.le hA
    have hAL := mul_le_of_le_one_left hLog hAsq
    have hD : A^2*(∫ x in Ioo (-2) 2, goeShiftVarianceEndpoint x)^2 ≤
        (∫ x in Ioo (-2) 2, goeShiftVarianceEndpoint x)^2 :=
      mul_le_of_le_one_left (sq_nonneg _) hAsq
    refine hE.2.trans ?_
    linarith only [hCA,hAL,hD]

end LevyProbe
