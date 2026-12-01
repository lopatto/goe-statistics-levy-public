module

public import Gaussian.ShiftMesoscopicProfile
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Integrated increments of the cutoff primitive, for the logarithmic variance upper bound. -/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the integral of the nonnegative increment over all
base points equals the displacement times the total cutoff-profile mass. -/
theorem integral_cutoffShiftPrimitive_increment {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hpC : Continuous p) (hp : Integrable p)
    (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, 0 ≤ p x)
    {h : ℝ} (hh : 0 ≤ h) :
    let g (x : ℝ) := χ x * p x
    let Δ (x : ℝ) := cutoffShiftPrimitive χ p (x + h) - cutoffShiftPrimitive χ p x
    (∀ x, 0 ≤ Δ x ∧ Δ x ≤ ∫ y, g y) ∧ Integrable Δ ∧ (∫ x, Δ x) = h * ∫ y, g y := by
  intro g Δ
  let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
  letI : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hg : Integrable g := integrable_mul_cutoffShiftProfile hχ.measurable hp hχRange
  have hgC : Continuous g := hχ.mul hpC
  have hg₀ (x : ℝ) : 0 ≤ g x := mul_nonneg (hχRange x).1 (hp₀ x)
  have hEq (x : ℝ) : Δ x = ∫ u, g (x + u) ∂ν := by
    change cutoffShiftPrimitive χ p (x + h) - cutoffShiftPrimitive χ p x = _
    rw [cutoffShiftPrimitive_add_sub_eq_intervalIntegral hχ hpC x h, intervalIntegral.integral_of_le hh]
  have hEqFun : Δ = fun x => ∫ u, g (x + u) ∂ν := funext hEq
  have hTrInt (u : ℝ) : Integrable (fun x => g (x + u)) :=
    ((measurePreserving_add_right (volume : Measure ℝ) u).integrable_comp_emb
      (Homeomorph.addRight u).isClosedEmbedding.measurableEmbedding).2 hg
  have hRect : Integrable (fun xy : ℝ × ℝ => g (xy.2 + xy.1)) (ν.prod volume) := by
    have hM : Continuous (fun xy : ℝ × ℝ => g (xy.2 + xy.1)) :=
      hgC.comp (show Continuous (fun xy : ℝ × ℝ => xy.2 + xy.1) by fun_prop)
    refine (integrable_prod_iff hM.aestronglyMeasurable).2 ⟨ae_of_all _ hTrInt, ?_⟩
    have hTrNorm (u : ℝ) : (∫ x, ‖g (x + u)‖) = ∫ x, ‖g x‖ :=
      integral_add_right_eq_self (fun x => ‖g x‖) u
    simp only [hTrNorm, integrable_const]
  refine ⟨fun x => ?_, ?_, ?_⟩
  · constructor
    · rw [hEq]
      exact integral_nonneg fun _ => hg₀ _
    · change cutoffShiftPrimitive χ p (x + h) - cutoffShiftPrimitive χ p x ≤ _
      unfold cutoffShiftPrimitive
      rw [intervalIntegral.integral_interval_sub_left (hgC.intervalIntegrable 0 (x + h))
        (hgC.intervalIntegrable 0 x), intervalIntegral.integral_of_le (le_add_of_nonneg_right hh)]
      exact setIntegral_le_integral hg (ae_of_all _ hg₀)
  · change Integrable Δ
    rw [hEqFun]
    exact hRect.integral_prod_right
  · change (∫ x, Δ x) = _
    rw [hEqFun]
    change (∫ x, ∫ u, g (x + u) ∂ν) = _
    rw [← integral_integral_swap hRect]
    simp_rw [integral_add_right_eq_self]
    rw [integral_const, smul_eq_mul]
    unfold ν
    rw [measureReal_restrict_apply_univ, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hh]

/-- `universalityperturbation2`: squared increments have two simultaneous bounds,
quadratic for small displacement from a Lipschitz estimate and linear for larger
displacement from the total profile mass. -/
theorem integral_sq_cutoffShiftPrimitive_increment_le {χ p : ℝ → ℝ} (hχ : Continuous χ)
    (hpC : Continuous p) (hp : Integrable p)
    (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hp₀ : ∀ x, 0 ≤ p x)
    {K : ℝ≥0} (hLip : LipschitzWith K (cutoffShiftPrimitive χ p)) {h : ℝ} (hh : 0 ≤ h) :
    let M := ∫ y, χ y * p y
    let Δ (x : ℝ) := cutoffShiftPrimitive χ p (x + h) - cutoffShiftPrimitive χ p x
    Integrable (fun x => (Δ x)^2) ∧ (∫ x, (Δ x)^2) ≤ min ((K : ℝ) * h) M * (h * M) := by
  intro M Δ
  obtain ⟨hRange, hΔ, hMean⟩ := integral_cutoffShiftPrimitive_increment hχ hpC hp hχRange hp₀ hh
  let b := min ((K : ℝ) * h) M
  have hD (x : ℝ) : Δ x ≤ b := by
    apply le_min _ (hRange x).2
    have hDist := hLip.dist_le_mul (x + h) x
    rw [Real.dist_eq, Real.dist_eq, show x + h - x = h by ring, abs_of_nonneg hh] at hDist
    exact (le_abs_self _).trans hDist
  have hB (x : ℝ) : (Δ x)^2 ≤ b * Δ x := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hD x) (hRange x).1
  have hI : Integrable (fun x => (Δ x)^2) := by
    refine (hΔ.const_mul b).mono' (hΔ.aestronglyMeasurable.pow _) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hB x
  refine ⟨hI, (integral_mono hI (hΔ.const_mul b) hB).trans_eq ?_⟩
  rw [integral_const_mul, hMean]

end LevyProbe
