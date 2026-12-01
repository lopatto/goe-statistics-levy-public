module

public import Gaussian.GOECentralLabelProbability
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The unordered tail event for central labels is superpolynomially rare. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped Topology

namespace LevyProbe

private def goeCentralLabelRadiusFactor : ℝ :=
  Real.log 2 / (64 * (1 + 16 * hermiteFunction 0 0 ^ 2))

private theorem goeCentralLabelRadiusFactor_pos : 0 < goeCentralLabelRadiusFactor := by
  unfold goeCentralLabelRadiusFactor
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

private theorem eventually_measureReal_localCount_ge_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (D : ℝ) : ∀ᶠ n : ℕ in atTop,
      let r := goeCentralLabelRadiusFactor * (n : ℝ) ^ (δ - 1 / 2)
      (orderedGoeOscillatorLaw n).real {x : Fin n → ℝ |
        (n : ℝ) ^ δ / 8 ≤ (coordinateCount (Icc (-r) r) x : ℝ)} ≤ (n : ℝ) ^ (-D) := by
  let c := goeCentralLabelRadiusFactor
  let C := 16 * hermiteFunction 0 0 ^ 2
  have hc : 0 < c := goeCentralLabelRadiusFactor_pos
  have hC : 0 ≤ C := by unfold C; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCoef : 2 * C * c ≤ Real.log 2 / 32 := by
    have hFrac : C / (1 + C) ≤ 1 := (div_le_one (by positivity : 0 < 1 + C)).mpr (by linarith)
    have hEq : 2 * C * c = (Real.log 2 / 32) * (C / (1 + C)) := by
      change 2 * C * (Real.log 2 / (64 * (1 + C))) = _
      field_simp
      ring
    rw [hEq]
    simpa using mul_le_mul_of_nonneg_left hFrac (show 0 ≤ Real.log 2 / 32 by positivity)
  have hRadSmall : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (δ - 1 / 2) ≤ 1 / 2 := by
    have hT : Tendsto (fun n : ℕ => c * (n : ℝ) ^ (δ - 1 / 2)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hδ')).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
      simpa only [neg_sub, mul_zero, Function.comp_apply] using h.const_mul c
    exact (hT.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h => h.le
  have hExp := eventually_exp_add_log_sub_rpow_le hδ (show 0 < Real.log 2 / 32 by positivity)
    (Real.log 2 / 2) 0 D
  filter_upwards [eventually_gt_atTop (0 : ℕ), hRadSmall, hExp] with n hn hSmall hTail
  let u := (n : ℝ) ^ δ
  let r := c * (n : ℝ) ^ (δ - 1 / 2)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu : 0 ≤ u := Real.rpow_nonneg hn'.le _
  have hr : 0 ≤ r := mul_nonneg hc.le (Real.rpow_nonneg hn'.le _)
  have hScale : r * Real.sqrt n = c * u := by
    dsimp [r, u]
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hn', sub_add_cancel]
  refine (measureReal_centralCount_ge_le hn hr hSmall (u / 8)).trans ?_
  refine le_trans ?_ hTail
  rw [Real.exp_le_exp]
  change Real.log 2 / 2 + (2 * r) * (C * Real.sqrt n) - (Real.log 2 / 2) * (u / 8) ≤
    Real.log 2 / 2 + 0 * Real.log n - (Real.log 2 / 32) * u
  rw [show (2 * r) * (C * Real.sqrt n) = 2 * C * (r * Real.sqrt n) by ring, hScale]
  nlinarith only [mul_le_mul_of_nonneg_right hCoef hu]

/-- Failure of the deterministic central label restriction at a specified radius. -/
def goeCentralLabelFailure (n center width : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ i : Fin n, (i.val + width < center ∨ center + width < i.val) ∧ |x i| ≤ r}

/-- Each central label failure event is measurable. -/
theorem measurableSet_goeCentralLabelFailure (n center width : ℕ) (r : ℝ) :
    MeasurableSet (goeCentralLabelFailure n center width r) := by
  rw [show goeCentralLabelFailure n center width r = ⋃ i : Fin n,
    {x : Fin n → ℝ | (i.val + width < center ∨ center + width < i.val) ∧ |x i| ≤ r} by
      ext x
      simp [goeCentralLabelFailure]]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : i.val + width < center ∨ center + width < i.val
  · simp only [hi, true_and]
    change MeasurableSet ((fun x : Fin n → ℝ => |x i|) ⁻¹' Iic r)
    exact (measurable_pi_apply i).abs measurableSet_Iic
  · simp [hi]

private theorem ae_monotone_orderedGoeOscillatorLaw {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x : Fin n → ℝ ∂orderedGoeOscillatorLaw n, Monotone x := by
  obtain ⟨a, ha⟩ := orderedGoeOscillatorLaw_eq_smul_density hn
  have hMeas := (Rigidity.isOpen_chamber n).measurableSet
  rw [ha, orderedGoeDensity, withDensity_indicator hMeas]
  refine (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)).ae_le ?_
  exact (ae_restrict_mem hMeas).mono fun x hx => (show StrictMono x from hx).monotone

/-- The central GOE label fluctuation in oscillator coordinates is
smaller than any prescribed polynomial probability. -/
theorem exists_eventually_measureReal_goeCentralLabelFailure_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ c > 0, ∀ D : ℝ, ∀ᶠ n : ℕ in atTop,
      (orderedGoeOscillatorLaw n).real
        (goeCentralLabelFailure n (n / 2) ⌊(n : ℝ) ^ δ⌋₊ (c * (n : ℝ) ^ (δ - 1 / 2))) ≤ (n : ℝ) ^ (-D) := by
  refine ⟨goeCentralLabelRadiusFactor, goeCentralLabelRadiusFactor_pos, fun D => ?_⟩
  have hHalf := eventually_measureReal_abs_centered_negativeCount_ge_le hδ (show 0 < (1 : ℝ) / 8 by norm_num) (D + 1)
  have hLocal := eventually_measureReal_localCount_ge_le hδ hδ' (D + 1)
  have hLarge := ((tendsto_rpow_atTop hδ).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_ge_atTop 8
  filter_upwards [hHalf, hLocal, hLarge, eventually_ge_atTop (2 : ℕ)] with n h1 h2 hU hn
  let u := (n : ℝ) ^ δ
  let r := goeCentralLabelRadiusFactor * (n : ℝ) ^ (δ - 1 / 2)
  let m := n / 2
  let d := ⌊u / 4⌋₊
  let w := ⌊u⌋₊
  let μ := orderedGoeOscillatorLaw n
  let S := goeCentralLabelFailure n m w r
  let A : Set (Fin n → ℝ) := {x | u / 8 ≤ |(coordinateCount (Iio 0) x : ℝ) - (n : ℝ) / 2|}
  let B : Set (Fin n → ℝ) := {x | u / 8 ≤ (coordinateCount (Icc (-r) r) x : ℝ)}
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU' : 8 ≤ u := hU
  have hu₀ : 0 ≤ u / 4 := by linarith
  have hr : 0 ≤ r := mul_nonneg goeCentralLabelRadiusFactor_pos.le (Real.rpow_nonneg hn'.le _)
  have hw : d + d ≤ w := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le hu₀, hU']
  have hCenter : |(n : ℝ) / 2 - (m : ℝ)| ≤ 1 := by
    have hLo : 2 * m ≤ n := by dsimp [m]; omega
    have hHi : n ≤ 2 * m + 2 := by dsimp [m]; omega
    have hLo' : 2 * (m : ℝ) ≤ n := by exact_mod_cast hLo
    have hHi' : (n : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast hHi
    rw [abs_of_nonneg (by linarith only [hLo'])]
    linarith only [hHi']
  have hSub : S ≤ᵐ[μ] A ∪ B := by
    filter_upwards [ae_monotone_orderedGoeOscillatorLaw (n := n) (by omega)] with x hx hS
    by_contra hNot
    have h1' : |(coordinateCount (Iio 0) x : ℝ) - (n : ℝ) / 2| < u / 8 := by
      exact lt_of_not_ge fun h => hNot (Or.inl h)
    have h2' : (coordinateCount (Icc (-r) r) x : ℝ) < u / 8 := by
      exact lt_of_not_ge fun h => hNot (Or.inr h)
    let a := coordinateCount (Iio 0) x
    have hDiff : |(a : ℝ) - (m : ℝ)| ≤ u / 4 := by
      rw [show (a : ℝ) - (m : ℝ) = ((a : ℝ) - (n : ℝ) / 2) + ((n : ℝ) / 2 - (m : ℝ)) by ring]
      exact (abs_add_le _ _).trans (by dsimp [a]; linarith only [h1', hCenter, hU'])
    obtain ⟨hLo, hHi⟩ := abs_le.mp hDiff
    have hLa : m - a ≤ d := by
      apply Nat.le_floor
      by_cases h : a ≤ m
      · rw [Nat.cast_sub h]
        linarith only [hLo]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
        exact hu₀
    have hHa : a - m ≤ d := by
      apply Nat.le_floor
      by_cases h : m ≤ a
      · rwa [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
        exact hu₀
    have hM₁ : m ≤ a + d := by omega
    have hM₂ : a ≤ m + d := by omega
    have hM₃ : coordinateCount (Icc (-r) r) x ≤ d := Nat.le_floor (by linarith only [h2', hU'])
    obtain ⟨i, hi, hxi⟩ := hS
    have hi' : i.val + (d + d) < m ∨ m + (d + d) < i.val := hi.imp (by omega) (by omega)
    exact (not_lt_of_ge hxi) (radius_lt_abs_coordinate_of_outside_central_labels hx hr hM₁ hM₂ hM₃ hi')
  change μ.real S ≤ (n : ℝ) ^ (-D)
  calc
    _ ≤ μ.real (A ∪ B) := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hSub)
    _ ≤ μ.real A + μ.real B := measureReal_union_le _ _
    _ ≤ (n : ℝ) ^ (-(D + 1)) + (n : ℝ) ^ (-(D + 1)) := by
      apply add_le_add
      · simpa only [one_div, inv_mul_eq_div] using h1
      · exact h2
    _ ≤ _ := by
      rw [neg_add_rev, add_comm (-1) (-D), Real.rpow_add hn', Real.rpow_neg_one, ← two_mul]
      have hInv : (2 : ℝ) * (n : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one₀ hn']
        exact_mod_cast hn
      have h := mul_le_mul_of_nonneg_right hInv (Real.rpow_nonneg hn'.le (-D))
      nlinarith only [h]

/-- Ascending GOE eigenvalues in the manuscript's unfolding at zero. -/
def goeAscendingUnfoldedTuple {n : ℕ} (x : UpperEntries n) : Fin n → ℝ :=
  ((n : ℝ) * semicircleDensity 0) • ascendingGOEEigenvalue x

/-- The centered ascending GOE tuple is measurable in the matrix entries. -/
theorem measurable_goeAscendingUnfoldedTuple (n : ℕ) : Measurable (goeAscendingUnfoldedTuple (n := n)) := by
  have hAsc : Measurable (ascendingGOEEigenvalue (n := n)) :=
    Measurable.of_eval fun i => measurable_sortedEigenvalue i.rev
  unfold goeAscendingUnfoldedTuple
  exact hAsc.const_smul ((n : ℝ) * semicircleDensity 0)

/-- Central labels contain the whole smaller unfolded window at zero with
probability at least one minus any prescribed inverse power of the size. -/
theorem exists_eventually_measureReal_goeUnfoldedCentralLabelFailure_le {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) : ∃ c > 0, ∀ D : ℝ, ∀ᶠ n : ℕ in atTop,
      (goe n).real (goeAscendingUnfoldedTuple ⁻¹'
        goeCentralLabelFailure n (n / 2) ⌊(n : ℝ) ^ δ⌋₊ (c * (n : ℝ) ^ δ)) ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨C, hC, hConcentration⟩ := exists_eventually_measureReal_goeCentralLabelFailure_le hδ hδ'
  let c := C / Real.pi
  have hc : 0 < c := div_pos hC Real.pi_pos
  refine ⟨c, hc, fun D => ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hConcentration D] with n hn hN
  let u := (n : ℝ) ^ δ
  let r := C * (n : ℝ) ^ (δ - 1 / 2)
  let d := goeHermiteMicroscopicScale n
  let m := n / 2
  let w := ⌊u⌋₊
  let T := goeCentralLabelFailure n m w r
  let A := goeCentralLabelFailure n m w (c * u)
  let f (x : UpperEntries n) := Real.sqrt ((n : ℝ) / 2) • ascendingGOEEigenvalue x
  have hAsc : Measurable (ascendingGOEEigenvalue (n := n)) :=
    Measurable.of_eval fun i => measurable_sortedEigenvalue i.rev
  have hScale : Measurable (fun x : Fin n → ℝ => Real.sqrt ((n : ℝ) / 2) • x) := by fun_prop
  have hMap : (orderedGoeOscillatorLaw n).real T = (goe n).real (f ⁻¹' T) := by
    rw [orderedGoeOscillatorLaw, Measure.map_map hScale hAsc]
    exact map_measureReal_apply (hScale.comp hAsc) (measurableSet_goeCentralLabelFailure n m w r)
  have hN' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : 0 < d := goeHermiteMicroscopicScale_pos hn
  have hρ : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hN'
  have hd' : d ≤ Real.pi / Real.sqrt (n : ℝ) :=
    (le_div_iff₀ hρ).mpr (goeHermiteMicroscopicScale_mul_sqrt_le hn)
  have hRad : d * (c * u) ≤ r := by
    refine (mul_le_mul_of_nonneg_right hd' (mul_nonneg hc.le (Real.rpow_nonneg hN'.le _))).trans_eq ?_
    dsimp [c, r, u]
    rw [Real.rpow_sub hN', ← Real.sqrt_eq_rpow]
    field_simp [Real.pi_ne_zero, hρ.ne']
  have hSub : goeAscendingUnfoldedTuple ⁻¹' A ⊆ f ⁻¹' T := by
    intro x hx
    obtain ⟨i, hi, hBound⟩ := hx
    refine ⟨i, hi, ?_⟩
    have hCoord : f x i = d * goeAscendingUnfoldedTuple x i := by
      change Real.sqrt ((n : ℝ) / 2) * ascendingGOEEigenvalue x i =
        d * (((n : ℝ) * semicircleDensity 0) * ascendingGOEEigenvalue x i)
      rw [← mul_assoc, goeHermiteMicroscopicScale_mul_unfolding hn]
    rw [hCoord, abs_mul, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left hBound hd.le).trans hRad
  exact (measureReal_mono hSub).trans (hMap ▸ hN)

end LevyProbe
