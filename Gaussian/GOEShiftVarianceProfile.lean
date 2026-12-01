module

public import Gaussian.GOEShiftVarianceEnergy
public import Gaussian.ShiftMesoscopicVarianceUpper

/-! The deterministic two-sided variance scale for the auxiliary GOE shift. -/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped Interval

namespace LevyProbe

/-- The sup norm of the profile primitive is bounded by its nonnegative cutoff mass. -/
theorem abs_cutoffShiftPrimitive_le_cutoffMass {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hp : Integrable p) (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, 0 ≤ p x) (x : ℝ) :
    |cutoffShiftPrimitive χ p x| ≤ ∫ y, χ y * p y := by
  let g (y : ℝ) := χ y * p y
  have hg : Integrable g := integrable_mul_cutoffShiftProfile hχ.measurable hp hχRange
  have hpos (y : ℝ) : 0 ≤ g y := mul_nonneg (hχRange y).1 (hp₀ y)
  have hNorm (y : ℝ) : ‖g y‖ = g y := by rw [Real.norm_eq_abs, abs_of_nonneg (hpos y)]
  change |∫ y in 0..x, g y| ≤ _
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g)).trans ?_
  simp_rw [hNorm]
  exact setIntegral_le_integral hg (ae_of_all _ hpos)

private theorem cutoffShiftPrimitive_eq_of_cutoff_zero_on_uIcc {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hp : Continuous p) {x y : ℝ} (hCut : ∀ z ∈ [[y, x]], χ z = 0) :
    cutoffShiftPrimitive χ p x = cutoffShiftPrimitive χ p y := by
  let g (z : ℝ) := χ z * p z
  have hg : Continuous g := hχ.mul hp
  have hZ : (∫ z in y..x, g z) = 0 := by
    calc
      _ = ∫ _ : ℝ in y..x, (0 : ℝ) := intervalIntegral.integral_congr (fun z hz => by
        simp only [g, hCut z hz, zero_mul])
      _ = _ := by simp
  apply sub_eq_zero.mp
  change (∫ z in 0..x, g z) - (∫ z in 0..y, g z) = 0
  rwa [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 x) (hg.intervalIntegrable 0 y)]

/-- `universalityperturbation2`: the deterministic GOE variance functional for the cutoff
heat-profile primitive has matching logarithmic lower and upper scales. The exact overall
BEYY variance is `goeShiftDifferenceEnergy / (2 * π²)` in the real ensemble. -/
theorem cutoffShiftPrimitive_goeShiftDifferenceEnergy_log_bounds {χ p : ℝ → ℝ}
    (hχ : Continuous χ) (hpC : Continuous p) (hp : Integrable p)
    (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, 0 ≤ p x)
    {C t ℓ : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht₂ : t ≤ 2) (hℓ : 0 < ℓ) (hℓ₁ : 2 * ℓ ≤ 1)
    (hShape : ∀ x, p x ≤ C * t / (x ^ 2 + t ^ 2))
    (hCut : ∀ u ∈ Icc (-ℓ) ℓ, χ u = 1)
    (hSupport : ∀ x, 1 / 2 ≤ |x| → χ x = 0)
    (hTail : 2 * C * t / ℓ ≤ (∫ x, p x) / 2) :
    let M := ∫ x, χ x * p x
    ((∫ x, p x) / 6) ^ 2 * Real.log (1 / (2 * ℓ)) ≤
      goeShiftDifferenceEnergy (cutoffShiftPrimitive χ p) ∧
    goeShiftDifferenceEnergy (cutoffShiftPrimitive χ p) ≤
      4 * (C * M + M^2 * Real.log (2 / t)) +
        128 * M^2 * (∫ x in Ioo (-2) 2, goeShiftVarianceEndpoint x)^2 := by
  intro M
  obtain ⟨K, _, hLip⟩ := exists_lipschitzWith_cutoffShiftPrimitive hχ hpC hχRange hp₀ hC ht hShape
  let f := cutoffShiftPrimitive χ p
  have hM : 0 ≤ M := integral_nonneg fun x => mul_nonneg (hχRange x).1 (hp₀ x)
  have hSup (x : ℝ) : |f x| ≤ M := abs_cutoffShiftPrimitive_le_cutoffMass hχ hp hχRange hp₀ x
  have hPos (x y : ℝ) (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) : f x = f y := by
    refine cutoffShiftPrimitive_eq_of_cutoff_zero_on_uIcc hχ hpC (fun u hu => ?_)
    exact hSupport u ((le_min hy hx).trans (hu.1.trans (le_abs_self u)))
  have hNeg (x y : ℝ) (hx : x ≤ -(1 / 2)) (hy : y ≤ -(1 / 2)) : f x = f y := by
    refine cutoffShiftPrimitive_eq_of_cutoff_zero_on_uIcc hχ hpC (fun u hu => ?_)
    have hu' : u ≤ -(1 / 2) := hu.2.trans (max_le hy hx)
    exact hSupport u ((show 1 / 2 ≤ -u by linarith).trans (neg_le_abs u))
  have hLower := cutoffShiftPrimitive_mesoscopicDifferenceEnergy_log_lower hχ hpC hp hχRange
    hp₀ hC ht hℓ hℓ₁ hShape hCut hTail
  refine ⟨hLower.trans (mesoscopicDifferenceEnergy_le_goeShiftDifferenceEnergy hLip.continuous.measurable hLip), ?_⟩
  have hUpper := cutoffShiftPrimitive_mesoscopicDifferenceEnergy_log_upper hχ hpC hp hχRange hp₀
    hC ht (T := 1) (by simpa using ht₂) hShape
  have hCompare := goeShiftDifferenceEnergy_le_central_add hLip.continuous.measurable hLip hM
    (fun x _ => hSup x) (fun x _ y _ => hPos x y) (fun x _ y _ => hNeg x y)
  calc
    _ ≤ 2 * (2 * (C * M + M^2 * Real.log (2 / t))) +
        128 * M^2 * (∫ x in Ioo (-2) 2, goeShiftVarianceEndpoint x)^2 :=
      hCompare.trans (add_le_add (mul_le_mul_of_nonneg_left
        (by simpa only [mul_one] using hUpper) (by norm_num)) le_rfl)
    _ = _ := by ring

end LevyProbe
