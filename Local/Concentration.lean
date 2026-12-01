module

public import Local.Resolvent
public import TauCeti.Probability.McDiarmid.Independent

/-! Concentration of Lipschitz diagonal-resolvent averages under independent lower rows. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- `fgjjnear`: the input block at site `i` includes its diagonal and all earlier entries. -/
abbrev LowerEntryBlock {n : ℕ} (i : Fin n) := {j : Fin n // j ≤ i} → ℝ

/-- `fgjjnear`: build the upper array by reflecting the independent lower blocks. -/
def upperFromLowerBlocks {n : ℕ} (b : ∀ i : Fin n, LowerEntryBlock i) : UpperEntries n :=
  fun a => b a.1.2 ⟨a.1.1, a.property⟩

theorem measurable_upperFromLowerBlocks {n : ℕ} :
    Measurable (upperFromLowerBlocks (n := n)) := by
  apply Measurable.of_eval
  intro a
  let j : {j : Fin n // j ≤ a.1.2} := ⟨a.1.1,a.property⟩
  have h : Measurable (fun r : LowerEntryBlock a.1.2 => r j) := measurable_pi_apply j
  exact h.comp (measurable_pi_apply a.1.2)

/-- `fgjjnear`: average a real test over the diagonal resolvent entries. -/
def diagonalTestAverage {n : ℕ} (x : UpperEntries n) (E η : ℝ) (f : ℂ → ℝ) : ℝ :=
  (∑ j, f (diagonalResolvent x j E η)) / (n : ℝ)

theorem measurable_diagonalTestAverage {n : ℕ} (E η : ℝ) (hη : η ≠ 0)
    {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable (fun x : UpperEntries n => diagonalTestAverage x E η f) := by
  have hj (j : Fin n) : Measurable (fun x : UpperEntries n => f (diagonalResolvent x j E η)) :=
    hf.comp (continuous_resolventEntry j j E η hη).measurable
  unfold diagonalTestAverage
  exact (Finset.measurable_fun_sum Finset.univ (fun j _ => hj j)).div_const (n : ℝ)

/-- `fgjjnear`: the average is centered by the average of its diagonal expectations. -/
theorem integral_diagonalTestAverage_eq_average_of_integrals
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ}
    (x : Ω → UpperEntries n) (hx : AEMeasurable x μ) (E η : ℝ) (hη : 0 < η)
    {f : ℂ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    (∫ ω, diagonalTestAverage (x ω) E η f ∂μ) =
      (∑ j, ∫ ω, f (diagonalResolvent (x ω) j E η) ∂μ) / (n : ℝ) := by
  have hInt (j : Fin n) : Integrable (fun ω => f (diagonalResolvent (x ω) j E η)) μ := by
    have hEntry : Measurable (fun y : UpperEntries n => diagonalResolvent y j E η) :=
      (continuous_resolventEntry j j E η hη.ne').measurable
    refine (integrable_const ((L : ℝ) * (1/η) + ‖f 0‖)).mono'
      (hf.continuous.measurable.comp_aemeasurable (hEntry.comp_aemeasurable hx)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    let z := diagonalResolvent (x ω) j E η
    calc
      ‖f z‖ ≤ ‖f z - f 0‖ + ‖f 0‖ := by simpa only [sub_add_cancel] using norm_add_le (f z - f 0) (f 0)
      _ ≤ (L : ℝ) * ‖z‖ + ‖f 0‖ := by
        simpa only [sub_zero] using add_le_add
          (LipschitzWith.norm_sub_le hf z 0) (le_rfl : ‖f 0‖ ≤ ‖f 0‖)
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
        (norm_diagonalResolvent_le_inv (x ω) j E η hη) L.coe_nonneg) le_rfl
  unfold diagonalTestAverage
  rw [integral_div, integral_finsetSum _ (fun j _ => hInt j)]

private theorem diagonalTestAverage_abs_sub_le_of_sameBlocks {n : ℕ} (hn : 0 < n)
    (b b' : ∀ i : Fin n, LowerEntryBlock i) (i : Fin n) (E η : ℝ) (hη : 0 < η)
    {f : ℂ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hb : ∀ j, j ≠ i → b j = b' j) :
    |diagonalTestAverage (upperFromLowerBlocks b) E η f -
      diagonalTestAverage (upperFromLowerBlocks b') E η f| ≤ 4*(L : ℝ)/((n : ℝ)*η) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsame (j k : Fin n) (hj : j ≠ i) (hk : k ≠ i) :
      symmetricFill (upperFromLowerBlocks b) j k =
        symmetricFill (upperFromLowerBlocks b') j k := by
    have hm : max j k ≠ i := by
      rcases le_total j k with h | h
      · simpa only [max_eq_right h] using hk
      · simpa only [max_eq_left h] using hj
    unfold symmetricFill upperFromLowerBlocks
    rw [hb (max j k) hm]
  unfold diagonalTestAverage
  rw [← sub_div, abs_div, abs_of_pos hN]
  calc
    _ ≤ ((L : ℝ)*(4/η))/(n : ℝ) := div_le_div_of_nonneg_right (by
      rw [← Real.norm_eq_abs]
      exact norm_sum_diagonal_test_sub_le_of_same_minor _ _ i E η hη hf hsame) hN.le
    _ = _ := by ring

/-- `fgjjnear`: the simultaneous lower-coordinate blocks may have arbitrary
internal dependence and arbitrary independent block distributions. -/
theorem measureReal_abs_diagonalTestAverage_sub_integral_le_of_independent_blocks
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} (hn : 0 < n)
    (B : ∀ i : Fin n, Ω → LowerEntryBlock i) (hB : iIndepFun B μ)
    (hMeas : ∀ i, AEMeasurable (B i) μ)
    (E η : ℝ) (hη : 0 < η) {f : ℂ → ℝ} {L : ℝ≥0}
    (hL : 0 < L) (hf : LipschitzWith L f) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |diagonalTestAverage (upperFromLowerBlocks (fun i => B i ω)) E η f -
      ∫ ω', diagonalTestAverage (upperFromLowerBlocks (fun i => B i ω')) E η f ∂μ|} ≤
      2 * Real.exp (-(n : ℝ) * η^2 * t^2 / (8*(L : ℝ)^2)) := by
  let A (b : ∀ i : Fin n, LowerEntryBlock i) := diagonalTestAverage (upperFromLowerBlocks b) E η f
  have hA : Measurable A :=
    (measurable_diagonalTestAverage E η hη.ne' hf.continuous.measurable).comp
      measurable_upperFromLowerBlocks
  let c (_i : Fin n) := (4*(L : ℝ)/((n : ℝ)*η)).toNNReal
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc (i : Fin n) : (c i : ℝ) = 4*(L : ℝ)/((n : ℝ)*η) := Real.coe_toNNReal _ (by positivity)
  have hbd (i : Fin n) (b b' : ∀ j : Fin n, LowerEntryBlock j)
      (hb : ∀ j, j ≠ i → b j = b' j) :
      |A b - A b'| ≤ (c i : ℝ) := by
    rw [hc i]
    exact diagonalTestAverage_abs_sub_le_of_sameBlocks hn b b' i E η hη hf hb
  have hTail := hB.measureReal_abs_sub_integral_ge_le_of_bounded_differences hMeas A hA c hbd ht
  have hScale : -2 * t^2 / (∑ i, (c i : ℝ)^2) =
      -(n : ℝ) * η^2 * t^2 / (8*(L : ℝ)^2) := by
    simp_rw [hc]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL' : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
    field_simp
    ring
  simpa only [A, hScale] using hTail

end LevyProbe
