module

public import Gaussian.GOECentralLabels
public import Gaussian.GOEDecimationConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Quantitative GOE count deviations for the central label restriction. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set TauCeti
open scoped Topology

namespace LevyProbe

/-- A nonnegative exponential tilt turns a real moment bound into an upper-tail bound. -/
theorem measureReal_expMoment_upper_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) {t a B : ℝ} (ht : 0 ≤ t)
    (hInt : Integrable (fun x => Real.exp (t * f x)) μ)
    (hExp : (∫ x, Real.exp (t * f x) ∂μ) ≤ Real.exp B) :
    μ.real {x | a ≤ f x} ≤ Real.exp (B - t * a) := by
  have hSubset : {x | a ≤ f x} ⊆ {x | Real.exp (t * a) ≤ Real.exp (t * f x)} :=
    fun _ hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht)
  refine (measureReal_mono hSubset).trans ?_
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => Real.exp_nonneg _) hInt _).trans hExp

/-- Explicit negative-count tail obtained using the two opposite real exponential tilts. -/
theorem measureReal_abs_centered_negativeCount_ge_le {n : ℕ} (hn : 4 ≤ n) (D : ℝ) :
    (orderedGoeOscillatorLaw n).real {x : Fin n → ℝ |
      D ≤ |(coordinateCount (Iio 0) x : ℝ) - (n : ℝ) / 2|} ≤
      2 * Real.exp (1 / 4 +
        ((16 * hermiteFunction 0 0 ^ 2) ^ 2 * (1 + 4 * (Nat.log 2 n + 1 : ℕ)) + 8) - D / 2) := by
  let μ := orderedGoeOscillatorLaw n
  let G (x : Fin n → ℝ) := (coordinateCount (Iio 0) x : ℝ) - (n : ℝ) / 2
  let V := (16 * hermiteFunction 0 0 ^ 2) ^ 2 * (1 + 4 * (Nat.log 2 n + 1 : ℕ)) + 8
  have hn' : 0 < n := by omega
  let A := hermiteRestrictionGram n (Iio 0)
  have hVar : (A * (1 - A)).trace ≤ V := trace_hermiteRestrictionGram_Iio_zero_variance_le n hn
  have hPos : (∫ x, Real.exp ((1 / 2 : ℝ) * G x) ∂μ) ≤ Real.exp (1 / 4 + V) := by
    have h := integral_exp_centered_coordinateCount_Iio_zero_orderedGoeOscillatorLaw_le hn'
      (t := 1 / 2) (by norm_num)
    norm_num at h
    exact h.trans (Real.exp_le_exp.mpr (by linarith only [hVar]))
  have hNeg : (∫ x, Real.exp ((1 / 2 : ℝ) * -G x) ∂μ) ≤ Real.exp (1 / 4 + V) := by
    have h := integral_exp_centered_coordinateCount_Iio_zero_orderedGoeOscillatorLaw_le hn'
      (t := -(1 / 2)) (by norm_num)
    norm_num at h
    have h' : (∫ x, Real.exp ((1 / 2 : ℝ) * -G x) ∂μ) ≤ Real.exp (1 / 4 + (A * (1 - A)).trace) := by
      simpa only [G, mul_neg, neg_mul] using h
    exact h'.trans (Real.exp_le_exp.mpr (by linarith only [hVar]))
  have hPosInt : Integrable (fun x => Real.exp ((1 / 2 : ℝ) * G x)) μ :=
    integrable_coordinateCount_test μ (s := Iio 0) measurableSet_Iio measurable_id
      (fun j => Real.exp ((1 / 2 : ℝ) * ((j : ℝ) - (n : ℝ) / 2)))
  have hNegInt : Integrable (fun x => Real.exp ((1 / 2 : ℝ) * -G x)) μ :=
    integrable_coordinateCount_test μ (s := Iio 0) measurableSet_Iio measurable_id
      (fun j => Real.exp ((1 / 2 : ℝ) * -((j : ℝ) - (n : ℝ) / 2)))
  have hTop := measureReal_expMoment_upper_tail μ G (a := D) (by norm_num) hPosInt hPos
  have hBot := measureReal_expMoment_upper_tail μ (fun x => -G x) (a := D) (by norm_num) hNegInt hNeg
  have hSubset : {x | D ≤ |G x|} ⊆ {x | D ≤ G x} ∪ {x | D ≤ -G x} := by
    intro x hx
    change D ≤ |G x| at hx
    rcases le_abs.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc
    _ ≤ μ.real ({x | D ≤ G x} ∪ {x | D ≤ -G x}) := measureReal_mono hSubset
    _ ≤ μ.real {x | D ≤ G x} + μ.real {x | D ≤ -G x} := measureReal_union_le _ _
    _ ≤ _ := by
      have h := add_le_add hTop hBot
      simpa only [← two_mul, one_div, inv_mul_eq_div] using h

/-- Explicit upper deviation for the central interval count. -/
theorem measureReal_centralCount_ge_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (D : ℝ) :
    (orderedGoeOscillatorLaw n).real {x : Fin n → ℝ | D ≤ (coordinateCount (Icc (-r) r) x : ℝ)} ≤
      Real.exp (Real.log 2 / 2 + (2 * r) * (16 * hermiteFunction 0 0 ^ 2 * Real.sqrt n) -
        (Real.log 2 / 2) * D) := by
  let μ := orderedGoeOscillatorLaw n
  let f (x : Fin n → ℝ) := (coordinateCount (Icc (-r) r) x : ℝ)
  let t := Real.log 2 / 2
  let B := t + (2 * r) * (16 * hermiteFunction 0 0 ^ 2 * Real.sqrt n)
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hInt : Integrable (fun x => Real.exp (t * f x)) μ :=
    integrable_coordinateCount_test μ (s := Icc (-r) r) measurableSet_Icc measurable_id
      (fun j => Real.exp (t * (j : ℝ)))
  have hExp : (∫ x, Real.exp (t * f x) ∂μ) ≤ Real.exp B :=
    (integral_two_rpow_half_coordinateCount_orderedGoeOscillatorLaw_le hn (-r) r).trans
      (Real.exp_le_exp.mpr (by
        change t + (hermiteRestrictionGram n (Icc (-r) r)).trace ≤ t + _
        linarith only [trace_hermiteRestrictionGram_Icc_le n hr hr']))
  exact measureReal_expMoment_upper_tail μ f ht hInt hExp

theorem eventually_exp_add_log_sub_rpow_le {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (A B D : ℝ) : ∀ᶠ n : ℕ in atTop,
      Real.exp (A + B * Real.log n - c * (n : ℝ) ^ δ) ≤ (n : ℝ) ^ (-D) := by
  let K := |B| + |D| + 1
  have hK : 0 < K := by unfold K; positivity
  let ε := c / (2 * K)
  have hε : 0 < ε := div_pos hc (by positivity)
  let hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSmall := ((isLittleO_log_rpow_atTop hδ).comp_tendsto hNat).bound hε
  have hLarge := ((tendsto_rpow_atTop hδ).comp hNat).eventually_ge_atTop (2 * |A| / c)
  filter_upwards [hSmall, hLarge, eventually_gt_atTop (0 : ℕ)] with n hS hL hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  change ‖Real.log n‖ ≤ ε * ‖(n : ℝ) ^ δ‖ at hS
  rw [Real.norm_of_nonneg hLog, Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)] at hS
  have h1 : K * Real.log n ≤ c * (n : ℝ) ^ δ / 2 := by
    refine (mul_le_mul_of_nonneg_left hS hK.le).trans_eq ?_
    dsimp [ε]
    field_simp [hK.ne']
  have h2 : |A| ≤ c * (n : ℝ) ^ δ / 2 := by
    change 2 * |A| / c ≤ (n : ℝ) ^ δ at hL
    have h3 := (div_le_iff₀ hc).mp hL
    nlinarith only [h3]
  have hBD : B + D ≤ K := by unfold K; linarith only [le_abs_self B, le_abs_self D]
  have hMul := mul_le_mul_of_nonneg_right hBD hLog
  rw [show (n : ℝ) ^ (-D) = Real.exp (Real.log n * (-D)) from Real.rpow_def_of_pos hn' (-D),
    Real.exp_le_exp]
  nlinarith only [h1, h2, hMul, le_abs_self A]

/-- The base-two integer logarithm is bounded by its real counterpart. -/
theorem natLog_two_cast_le {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
  have hCast : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h := Real.log_le_log (show 0 < (2 : ℝ) ^ Nat.log 2 n by positivity) hCast
  rw [Real.log_pow] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr h

/-- A polynomial-width deviation of the GOE negative count has arbitrarily small polynomial probability. -/
theorem eventually_measureReal_abs_centered_negativeCount_ge_le {δ c : ℝ} (hδ : 0 < δ)
    (hc : 0 < c) (D : ℝ) : ∀ᶠ n : ℕ in atTop,
      (orderedGoeOscillatorLaw n).real {x : Fin n → ℝ |
        c * (n : ℝ) ^ δ ≤ |(coordinateCount (Iio 0) x : ℝ) - (n : ℝ) / 2|} ≤ (n : ℝ) ^ (-D) := by
  let C := (16 * hermiteFunction 0 0 ^ 2) ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  let A := Real.log 2 + 1 / 4 + 5 * C + 8
  let B := 4 * C / Real.log 2
  have ht := eventually_exp_add_log_sub_rpow_le hδ (show 0 < c / 2 by positivity) A B D
  filter_upwards [eventually_ge_atTop (4 : ℕ), ht] with n hn hN
  refine (measureReal_abs_centered_negativeCount_ge_le hn (c * (n : ℝ) ^ δ)).trans ?_
  refine le_trans ?_ hN
  rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Real.exp_add, Real.exp_le_exp]
  have h := natLog_two_cast_le (n := n) (by omega)
  have hMul := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * C by positivity)
  simp only [Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  push_cast
  change Real.log 2 + (1 / 4 + (C * (1 + 4 * ((Nat.log 2 n : ℝ) + 1)) + 8) -
    c * (n : ℝ) ^ δ / 2) ≤ Real.log 2 + 1 / 4 + 5 * C + 8 + 4 * C / Real.log 2 * Real.log n -
    c / 2 * (n : ℝ) ^ δ
  have hMul' : 4 * C * (Nat.log 2 n : ℝ) ≤ 4 * C / Real.log 2 * Real.log n :=
    hMul.trans_eq (by ring)
  nlinarith only [hMul']

end LevyProbe
