module

public import Gaussian.GOEGUEUniformCutVariance
public import Gaussian.OscillatorSemicircleTailGap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A fixed Airy-scale cut leaves only bounded semicircle mass on either side. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- The outermost cutoff needed for logarithmic count variance. -/
def hermiteVarianceCutoff (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) + 1 - 4 * (2 * (n : ℝ) + 1) ^ (1 / 3 : ℝ))

theorem hermiteVarianceCutoff_properties {n : ℕ} (hn : 64 ≤ n) :
    0 < hermiteVarianceCutoff n ∧
      hermiteVarianceCutoff n ≤ Real.sqrt (2 * (n : ℝ)) ∧
      hermiteModePotential n (hermiteVarianceCutoff n) = 4 * (2 * (n : ℝ) + 1) ^ (1 / 3 : ℝ) := by
  let T := 2 * (n : ℝ) + 1
  let q := 4 * T ^ (1 / 3 : ℝ)
  let r := hermiteVarianceCutoff n
  have hN : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : 64 ≤ T := by unfold T; linarith only [hN]
  have hT' : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 64).trans hT
  have hS : (8 : ℝ) ≤ Real.sqrt T := by
    have h := Real.sqrt_le_sqrt hT
    have h₀ : Real.sqrt (64 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h₀] at h
  have hS2 : (Real.sqrt T) ^ 2 = T := Real.sq_sqrt (zero_le_one.trans hT')
  have hqlo : 1 ≤ q := by
    unfold q
    have h := Real.one_le_rpow hT' (by norm_num : 0 ≤ (1 / 3 : ℝ))
    linarith only [h]
  have hqhi : q ≤ T / 2 := by
    have hPow : T ^ (1 / 3 : ℝ) ≤ Real.sqrt T := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hT' (by norm_num)
    have hMul := mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg T)
    unfold q
    nlinarith only [hPow, hMul, hS2]
  have hTR : 0 < T - q := by linarith only [hT, hqhi]
  have hr : r = Real.sqrt (T - q) := rfl
  change 0 < r ∧ r ≤ Real.sqrt (2 * (n : ℝ)) ∧ hermiteModePotential n r = q
  refine ⟨by rw [hr]; exact Real.sqrt_pos.mpr hTR, ?_, ?_⟩
  · rw [hr]
    apply Real.sqrt_le_sqrt
    unfold T
    linarith only [hqlo]
  · change T - r ^ 2 = q
    rw [hr, Real.sq_sqrt hTR.le]
    ring

/-- The left reference count for the oscillator semicircle. -/
def oscillatorSemicircleCount (n : ℕ) (x : ℝ) : ℝ :=
  ∫ y in Iio x, oscillatorSemicircleDensity n y

theorem oscillatorSemicircleCount_nonneg (n : ℕ) (x : ℝ) : 0 ≤ oscillatorSemicircleCount n x :=
  integral_nonneg fun y => oscillatorSemicircleDensity_nonneg n y

theorem oscillatorSemicircleCount_monotone (n : ℕ) : Monotone (oscillatorSemicircleCount n) := by
  intro x y hxy
  exact setIntegral_mono_set (integrable_oscillatorSemicircleDensity n).integrableOn
    (ae_of_all _ (oscillatorSemicircleDensity_nonneg n)) (ae_of_all _ (Iio_subset_Iio hxy))

theorem oscillatorSemicircleCount_le_total {n : ℕ} (hn : 0 < n) (x : ℝ) :
    oscillatorSemicircleCount n x ≤ n := by
  rw [← integral_oscillatorSemicircleDensity n hn]
  exact setIntegral_le_integral (integrable_oscillatorSemicircleDensity n)
    (ae_of_all _ (oscillatorSemicircleDensity_nonneg n))

theorem oscillatorSemicircleCount_sub_le (n : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    oscillatorSemicircleCount n y - oscillatorSemicircleCount n x ≤
      Real.sqrt (2 * (n : ℝ)) * (y - x) := by
  let f := oscillatorSemicircleDensity n
  let R := Real.sqrt (2 * (n : ℝ))
  have hF := integrable_oscillatorSemicircleDensity n
  have hUnion : Iic y = Iic x ∪ Ioc x y := by
    ext t
    constructor
    · intro ht
      by_cases htx : t ≤ x
      · exact Or.inl htx
      · exact Or.inr ⟨lt_of_not_ge htx, ht⟩
    · rintro (h | h)
      · exact h.trans hxy
      · exact h.2
  have hDisj : Disjoint (Iic x) (Ioc x y) :=
    disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge h₁ h₂.1
  have hBetween : oscillatorSemicircleCount n y - oscillatorSemicircleCount n x = ∫ t in x..y, f t := by
    unfold oscillatorSemicircleCount
    rw [← integral_Iic_eq_integral_Iio, ← integral_Iic_eq_integral_Iio, hUnion,
      setIntegral_union hDisj measurableSet_Ioc hF.integrableOn hF.integrableOn,
      intervalIntegral.integral_of_le hxy, add_sub_cancel_left]
  have hD (t : ℝ) : f t ≤ R := by
    have hπ : 1 ≤ Real.pi := (by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le
    unfold f oscillatorSemicircleDensity
    refine (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg t))) Real.pi_pos.le).trans ?_
    exact div_le_self (Real.sqrt_nonneg _) hπ
  rw [hBetween]
  calc
    _ ≤ ∫ _t in x..y, R := intervalIntegral.integral_mono_on hxy hF.intervalIntegrable
      (continuous_const.intervalIntegrable x y) (fun t _ => hD t)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- At the outer cutoff, at most four units of comparison mass remain in each tail. -/
theorem oscillatorSemicircleCount_varianceCutoff_tails {n : ℕ} (hn : 64 ≤ n) :
    oscillatorSemicircleCount n (-hermiteVarianceCutoff n) ≤ 4 ∧
      (n : ℝ) - oscillatorSemicircleCount n (hermiteVarianceCutoff n) ≤ 4 := by
  let r := hermiteVarianceCutoff n
  have hn' : 0 < n := by omega
  obtain ⟨hr, _, hGap⟩ := hermiteVarianceCutoff_properties hn
  have hG : hermiteOscillatorGap n r = 4 * (2 * (n : ℝ) + 1) ^ (1 / 3 : ℝ) := hGap
  have hT : 1 ≤ 2 * (n : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  have hOne : 1 ≤ hermiteOscillatorGap n r := by
    rw [hG]
    have h := Real.one_le_rpow hT (by norm_num : 0 ≤ (1 / 3 : ℝ))
    linarith only [h]
  have hTail := integral_Ioi_oscillatorSemicircleDensity_le_four_of_gap hn' hr.le hOne hG.le
  have hReflect := integral_comp_neg_Iic (-r) (oscillatorSemicircleDensity n)
  simp_rw [oscillatorSemicircleDensity_neg, neg_neg] at hReflect
  have hComplement := integral_add_compl (s := Iic r) measurableSet_Iic (integrable_oscillatorSemicircleDensity n)
  rw [compl_Iic, integral_oscillatorSemicircleDensity n hn'] at hComplement
  constructor
  · change (∫ y in Iio (-r), oscillatorSemicircleDensity n y) ≤ 4
    rwa [← integral_Iic_eq_integral_Iio, hReflect]
  · change (n : ℝ) - (∫ y in Iio r, oscillatorSemicircleDensity n y) ≤ 4
    rw [← integral_Iic_eq_integral_Iio]
    linarith only [hComplement, hTail]

end LevyProbe
