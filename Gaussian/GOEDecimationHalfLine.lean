module

public import Gaussian.GOEDecimationCountTransport
public import Gaussian.GOEHermiteModel
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Deterministic even-rank discrepancy and the exact centering of the
negative GOE eigenvalue count. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set TauCeti
open scoped BigOperators

namespace LevyProbe

/-- A prefix has either equally many even and odd ranks or one more odd rank. -/
theorem coordinateCount_Iio_bounds_evenRankSubtuple {n : ℕ} {x : Fin (n + (n + 1)) → ℝ}
    (hx : Monotone x) (r : ℝ) :
    2 * coordinateCount (Iio r) (evenRankSubtuple x) ≤ coordinateCount (Iio r) x ∧
      coordinateCount (Iio r) x ≤ 2 * coordinateCount (Iio r) (evenRankSubtuple x) + 1 := by
  classical
  let e := finCongr (by omega : 2 * n + 1 = n + (n + 1))
  let z := x ∘ e
  have hz : Monotone z := hx.comp (fun i j hij => hij)
  let O := coordinateCount (Iio r) (z ∘ oddRankEmbedding n)
  let E := coordinateCount (Iio r) (z ∘ evenRankEmbedding n)
  have h₁ : E ≤ O := by
    simp only [O, E, coordinateCount_eq_sum, Function.comp_apply]
    rw [Fin.sum_univ_castSucc]
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans (Nat.le_add_right _ _)
    have hRank : oddRankEmbedding n i.castSucc ≤ evenRankEmbedding n i := by
      change 2 * i.val ≤ 2 * i.val + 1
      omega
    by_cases h : z (evenRankEmbedding n i) < r
    · simp [h, (hz hRank).trans_lt h]
    · simp [h]
  have h₂ : O ≤ E + 1 := by
    simp only [O, E, coordinateCount_eq_sum, Function.comp_apply]
    rw [Fin.sum_univ_succ]
    have hFirst : (if z (oddRankEmbedding n 0) ∈ Iio r then 1 else 0 : ℕ) ≤ 1 := by
      split_ifs <;> omega
    have hRest : (∑ i : Fin n, if z (oddRankEmbedding n i.succ) ∈ Iio r then 1 else 0 : ℕ) ≤
        ∑ i : Fin n, if z (evenRankEmbedding n i) ∈ Iio r then 1 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      have hRank : evenRankEmbedding n i ≤ oddRankEmbedding n i.succ := by
        change 2 * i.val + 1 ≤ 2 * (i.val + 1)
        omega
      by_cases h : z (oddRankEmbedding n i.succ) < r
      · simp [h, (hz hRank).trans_lt h]
      · simp [h]
    omega
  have hSplit : coordinateCount (Iio r) x = E + O := by
    rw [← coordinateCount_comp_equiv (Iio r) x e]
    exact coordinateCount_eq_evenRank_add_oddRank (Iio r) z
  change 2 * E ≤ coordinateCount (Iio r) x ∧ coordinateCount (Iio r) x ≤ 2 * E + 1
  omega

private theorem goeHermiteWeight_neg (n : ℕ) (x : Fin n → ℝ) :
    goeHermiteWeight n (-x) = goeHermiteWeight n x := by
  have h (i j : Fin n) : hermiteEvaluationMatrix n (-x) i j =
      (-1 : ℝ) ^ i.val * hermiteEvaluationMatrix n x i j := by
    change hermiteFunction i.val (-(x j)) = _
    rw [hermiteFunction_neg]
    rfl
  unfold goeHermiteWeight
  rw [show hermiteEvaluationMatrix n (-x) = of (fun i j =>
    (-1 : ℝ) ^ i.val * hermiteEvaluationMatrix n x i j) from Matrix.ext h,
    Matrix.det_mul_column, abs_mul, Finset.abs_prod]
  simp

private theorem coordinateCount_Iio_zero_neg_add {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ≠ 0) :
    coordinateCount (Iio 0) (-x) + coordinateCount (Iio 0) x = n := by
  classical
  simp only [coordinateCount_eq_sum, ← Finset.sum_add_distrib]
  have h (i : Fin n) : (if (-x) i ∈ Iio 0 then 1 else 0) + (if x i ∈ Iio 0 then 1 else 0) = (1 : ℕ) := by
    by_cases hi : x i < 0
    · simp [hi, hi.le]
    · have hpos : 0 < x i := lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm (hx i))
      simp [hi, hpos]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact Nat.cast_id n

/-- Any real function of the finite count is integrable under a finite measure. -/
theorem integrable_coordinateCount_test {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set ℝ} (hs : MeasurableSet s)
    {x : X → Fin n → ℝ} (hx : Measurable x) (f : ℕ → ℝ) :
    Integrable (fun z => f (coordinateCount s (x z))) μ := by
  have hm := (Measurable.of_discrete (f := f)).comp ((measurable_coordinateCount hs).comp hx)
  apply (integrable_const (∑ j ∈ Finset.range (n + 1), ‖f j‖)).mono' hm.aestronglyMeasurable
  filter_upwards with z
  exact Finset.single_le_sum (fun j _ => norm_nonneg (f j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (coordinateCount_le s (x z))))

private theorem integral_coordinateCount_Iio_zero_goeHermiteModel (n : ℕ) :
    (∫ x : Fin n → ℝ, (coordinateCount (Iio 0) x : ℝ) ∂goeHermiteModel n) = (n : ℝ) / 2 := by
  let f (x : Fin n → ℝ) := (coordinateCount (Iio 0) x : ℝ)
  let μ := goeHermiteModel n
  let E : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.neg _
  have hE : MeasurePreserving E (volume : Measure (Fin n → ℝ)) volume := by
    exact volume_preserving_pi (fun _ : Fin n => Measure.measurePreserving_neg (volume : Measure ℝ))
  have hF : (∫ x, f (E x) ∂μ) = ∫ x, f x ∂μ := by
    rw [integral_goeHermiteModel, integral_goeHermiteModel]
    congr 1
    have h := hE.integral_comp' (fun x => f x * goeHermiteWeight n x)
    simpa only [show ∀ x, goeHermiteWeight n (E x) = goeHermiteWeight n x from goeHermiteWeight_neg n] using h
  have hNeg : ∀ᵐ x : Fin n → ℝ ∂μ, ∀ i, x i ≠ 0 := by
    apply (withDensity_absolutelyContinuous volume _).ae_le
    change ∀ᵐ x : Fin n → ℝ ∂(volume : Measure (Fin n → ℝ)), ∀ i, x i ≠ 0
    rw [ae_all_iff]
    intro i
    exact Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 0
  have hInt : Integrable f μ := integrable_coordinateCount_test μ measurableSet_Iio measurable_id Nat.cast
  have hInt' : Integrable (fun x => f (E x)) μ :=
    integrable_coordinateCount_test μ measurableSet_Iio E.measurable Nat.cast
  have hSum : (∫ x, f (E x) + f x ∂μ) = (n : ℝ) := by
    calc
      _ = ∫ _ : Fin n → ℝ, (n : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hNeg] with x hx
        change (coordinateCount (Iio 0) (-x) : ℝ) + (coordinateCount (Iio 0) x : ℝ) = (n : ℝ)
        exact_mod_cast coordinateCount_Iio_zero_neg_add x hx
      _ = _ := by simp [μ]
  rw [integral_add hInt' hInt, hF] at hSum
  exact eq_div_of_mul_eq (by norm_num) (by linarith only [hSum])

/-- The ascending GOE oscillator spectrum contains on average half its eigenvalues below zero. -/
theorem integral_coordinateCount_Iio_zero_orderedGoeOscillatorLaw {n : ℕ} (hn : 0 < n) :
    (∫ x : Fin n → ℝ, (coordinateCount (Iio 0) x : ℝ) ∂orderedGoeOscillatorLaw n) = (n : ℝ) / 2 := by
  let f (x : Fin n → ℝ) := (coordinateCount (Iio 0) x : ℝ)
  have hf : Measurable f := (Measurable.of_discrete (f := fun j : ℕ => (j : ℝ))).comp
    (measurable_coordinateCount measurableSet_Iio)
  rw [← map_goeHermiteModel_sortDistinctTuple hn,
    integral_map (measurable_sortDistinctTuple n).aemeasurable hf.aestronglyMeasurable,
    ← integral_coordinateCount_Iio_zero_goeHermiteModel n]
  apply integral_congr_ae
  have hAE : ∀ᵐ x ∂goeHermiteModel n, Function.Injective x :=
    (withDensity_absolutelyContinuous volume _).ae_le (ae_injective_tuple_volume n)
  filter_upwards [hAE] with x hx
  simp only [f, (sortDistinctTuple_count_and_strictMono hx (Iio 0)).1]

end LevyProbe
