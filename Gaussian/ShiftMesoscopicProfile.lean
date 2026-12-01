module

public import Gaussian.ShiftMesoscopicVariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! A cutoff primitive of the normalized LSY heat profile has a logarithmic variance. -/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped NNReal

namespace LevyProbe

private theorem inv_sq_eq_rpow_neg_two_at_pos {x : ℝ} (hx : 0 < x) :
    (x ^ 2)⁻¹ = x ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hx.le, Real.rpow_two]

private theorem integralOn_inv_sq_Ioi {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi ℓ) ∧
      (∫ x in Ioi ℓ, (x ^ 2)⁻¹) = ℓ⁻¹ := by
  have hInt := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hℓ
  have hRpow : (∫ x in Ioi ℓ, x ^ (-2 : ℝ)) = ℓ⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hℓ]
    norm_num [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg hℓ.le]
  refine ⟨hInt.congr_fun (fun x hx => (inv_sq_eq_rpow_neg_two_at_pos (hℓ.trans hx)).symm)
    measurableSet_Ioi, ?_⟩
  rw [← hRpow]
  exact setIntegral_congr_fun measurableSet_Ioi
    (fun x hx => inv_sq_eq_rpow_neg_two_at_pos (hℓ.trans hx))

private theorem integral_profile_Ioi_le {p : ℝ → ℝ} (hp : Integrable p)
    {C t ℓ : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (hℓ : 0 < ℓ)
    (hShape : ∀ x, p x ≤ C * t / (x ^ 2 + t ^ 2)) :
    (∫ x in Ioi ℓ, p x) ≤ C * t / ℓ := by
  obtain ⟨hInv, hInvI⟩ := integralOn_inv_sq_Ioi hℓ
  calc
    _ ≤ ∫ x in Ioi ℓ, (C * t) * (x ^ 2)⁻¹ := by
      refine setIntegral_mono_on hp.integrableOn (hInv.const_mul _) measurableSet_Ioi (fun x hx => ?_)
      have hx₀ : 0 < x := hℓ.trans hx
      rw [← div_eq_mul_inv]
      refine (hShape x).trans (div_le_div_of_nonneg_left (mul_nonneg hC ht.le) (by positivity) ?_)
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, hInvI, div_eq_mul_inv]

/-- `universalityperturbation2`: the Cauchy envelope puts all but `2Ct/ℓ` of the
profile's Lebesgue mass inside the centered interval of radius `ℓ`. -/
theorem integral_Icc_profile_ge {p : ℝ → ℝ} (hp : Integrable p)
    {C t ℓ : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (hℓ : 0 < ℓ)
    (hShape : ∀ x, p x ≤ C * t / (x ^ 2 + t ^ 2)) :
    (∫ x, p x) - 2 * C * t / ℓ ≤ ∫ x in Icc (-ℓ) ℓ, p x := by
  have hR := integral_profile_Ioi_le hp hC ht hℓ hShape
  have hNeg : Integrable (fun x : ℝ => p (-x)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding).2 hp
  have hLeft : (∫ x in Iio (-ℓ), p x) ≤ C * t / ℓ := by
    have h := integral_profile_Ioi_le hNeg hC ht hℓ
      (fun x => by simpa only [neg_sq] using hShape (-x))
    rwa [integral_comp_neg_Ioi, integral_Iic_eq_integral_Iio] at h
  have hComp : (Icc (-ℓ) ℓ)ᶜ = Iio (-ℓ) ∪ Ioi ℓ := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hDisjoint : Disjoint (Iio (-ℓ)) (Ioi ℓ) := by
    refine Set.disjoint_left.2 fun x hx hy => ?_
    have h₀ : x < -ℓ := hx
    have h₁ : ℓ < x := hy
    linarith
  have hTail : (∫ x in (Icc (-ℓ) ℓ)ᶜ, p x) ≤ 2 * C * t / ℓ := by
    rw [hComp, setIntegral_union hDisjoint measurableSet_Ioi hp.integrableOn hp.integrableOn]
    calc
      _ ≤ C * t / ℓ + C * t / ℓ := add_le_add hLeft hR
      _ = _ := by ring
  rw [← integral_add_compl (s := Icc (-ℓ) ℓ) measurableSet_Icc hp]
  linarith only [hTail]

/-- The cutoff primitive that replaces the homogenized linear shift. The profile can be
normalized in physical coordinates or in index coordinates. -/
def cutoffShiftPrimitive (χ p : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in 0..x, χ y * p y

theorem hasDerivAt_cutoffShiftPrimitive {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hp : Continuous p) (x : ℝ) : HasDerivAt (cutoffShiftPrimitive χ p) (χ x * p x) x := by
  have h := hχ.mul hp
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- The increment of the cutoff primitive is the integral of its slope over the displacement. -/
theorem cutoffShiftPrimitive_add_sub_eq_intervalIntegral {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hp : Continuous p) (x h : ℝ) :
    cutoffShiftPrimitive χ p (x + h) - cutoffShiftPrimitive χ p x =
      ∫ u in 0..h, χ (x + u) * p (x + u) := by
  let g (u : ℝ) := χ u * p u
  have hg : Continuous g := hχ.mul hp
  change (∫ u in 0..x + h, g u) - (∫ u in 0..x, g u) = ∫ u in 0..h, g (x + u)
  rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 _)
    (hg.intervalIntegrable 0 _)]
  symm
  simpa only [add_zero] using
    (intervalIntegral.integral_comp_add_left (f := g) (a := 0) (b := h) x)

/-- Multiplication by a bounded cutoff preserves the integrability of the heat profile. -/
theorem integrable_mul_cutoffShiftProfile {χ p : ℝ → ℝ} (hχ : Measurable χ)
    (hp : Integrable p) (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => χ x * p x) := by
  refine hp.norm.mono' (hχ.aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
  refine ae_of_all _ fun x => ?_
  rw [norm_mul, Real.norm_eq_abs (χ x), abs_of_nonneg (hχRange x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχRange x).2

private theorem cutoffShiftPrimitive_jump_ge {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hp : Continuous p) (hχ₀ : ∀ x, 0 ≤ χ x) (hp₀ : ∀ x, 0 ≤ p x) {ℓ x y : ℝ}
    (hℓ : 0 ≤ ℓ) (hCut : ∀ u ∈ Icc (-ℓ) ℓ, χ u = 1) (hx : ℓ ≤ x) (hy : y ≤ -ℓ) :
    (∫ u in Icc (-ℓ) ℓ, p u) ≤ cutoffShiftPrimitive χ p x - cutoffShiftPrimitive χ p y := by
  let g (u : ℝ) := χ u * p u
  have hg : Continuous g := hχ.mul hp
  have hYX : y ≤ x := by linarith
  have hEq : cutoffShiftPrimitive χ p x - cutoffShiftPrimitive χ p y = ∫ u in Icc y x, g u := by
    change (∫ u in 0..x, g u) - (∫ u in 0..y, g u) = _
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 x)
      (hg.intervalIntegrable 0 y), intervalIntegral.integral_of_le hYX, integral_Icc_eq_integral_Ioc]
  rw [hEq]
  calc
    _ = ∫ u in Icc (-ℓ) ℓ, g u := setIntegral_congr_fun measurableSet_Icc
      (fun u hu => by simp only [g, hCut u hu, one_mul])
    _ ≤ _ := setIntegral_mono_set hg.integrableOn_Icc
      (ae_of_all _ fun u => mul_nonneg (hχ₀ u) (hp₀ u))
      (ae_of_all _ fun u hu => ⟨hy.trans hu.1, hu.2.trans hx⟩)

/-- The primitive of a nonnegative profile with the Cauchy envelope has a uniform slope bound. -/
theorem exists_lipschitzWith_cutoffShiftPrimitive {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hp : Continuous p) (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, 0 ≤ p x)
    {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (hShape : ∀ x, p x ≤ C * t / (x ^ 2 + t ^ 2)) :
    ∃ K : ℝ≥0, (K : ℝ) = C / t ∧ LipschitzWith K (cutoffShiftPrimitive χ p) := by
  let K : ℝ≥0 := ⟨C / t, div_nonneg hC ht.le⟩
  refine ⟨K, rfl, lipschitzWith_of_nnNorm_deriv_le
    (fun x => (hasDerivAt_cutoffShiftPrimitive hχ hp x).differentiableAt) (fun x => ?_)⟩
  rw [(hasDerivAt_cutoffShiftPrimitive hχ hp x).deriv]
  change ((‖χ x * p x‖₊ : ℝ) ≤ (K : ℝ))
  rw [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχRange x).1 (hp₀ x))]
  calc
    _ ≤ p x := mul_le_of_le_one_left (hp₀ x) (hχRange x).2
    _ ≤ _ := (hShape x).trans (by
      change C * t / (x ^ 2 + t ^ 2) ≤ C / t
      calc
        _ ≤ C * t / t ^ 2 := div_le_div_of_nonneg_left (mul_nonneg hC ht.le)
          (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
        _ = _ := by field_simp [ht.ne'])

/-- `universalityperturbation2`: a cutoff primitive of a positive Cauchy-envelope profile
has the logarithmic variance required by LSY v4, (6.8). The conclusion retains the
profile's exact mass, so it applies in either density normalization. -/
theorem cutoffShiftPrimitive_mesoscopicDifferenceEnergy_log_lower {χ p : ℝ → ℝ}
    (hχ : Continuous χ) (hpC : Continuous p) (hp : Integrable p)
    (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, 0 ≤ p x)
    {C t ℓ T : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (hℓ : 0 < ℓ) (hT : 2 * ℓ ≤ T)
    (hShape : ∀ x, p x ≤ C * t / (x ^ 2 + t ^ 2))
    (hCut : ∀ u ∈ Icc (-ℓ) ℓ, χ u = 1)
    (hTail : 2 * C * t / ℓ ≤ (∫ x, p x) / 2) :
    ((∫ x, p x) / 6) ^ 2 * Real.log (T / (2 * ℓ)) ≤
      mesoscopicDifferenceEnergy (cutoffShiftPrimitive χ p) T := by
  obtain ⟨K, _, hLip⟩ := exists_lipschitzWith_cutoffShiftPrimitive hχ hpC hχRange hp₀ hC ht hShape
  have hMass : (∫ x, p x) / 2 ≤ ∫ x in Icc (-ℓ) ℓ, p x := by
    linarith only [integral_Icc_profile_ge hp hC ht hℓ hShape, hTail]
  have hMass₀ : 0 ≤ (∫ x, p x) / 2 := div_nonneg (integral_nonneg hp₀) (by positivity)
  have hJump (x : ℝ) (hx : x ∈ Icc ℓ T) (y : ℝ) (hy : y ∈ Icc (-T) (-ℓ)) :
      (∫ u, p u) / 2 ≤ cutoffShiftPrimitive χ p x - cutoffShiftPrimitive χ p y :=
    hMass.trans (cutoffShiftPrimitive_jump_ge hχ hpC (fun x => (hχRange x).1) hp₀ hℓ.le hCut hx.1 hy.2)
  have h := mesoscopicDifferenceEnergy_log_lower hLip.continuous.measurable hℓ hT hMass₀
    hLip.lipschitzOnWith hJump
  rwa [show (∫ x, p x) / 2 / 3 = (∫ x, p x) / 6 by ring] at h

end LevyProbe
