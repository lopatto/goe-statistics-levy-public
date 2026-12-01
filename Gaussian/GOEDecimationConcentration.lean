module

public import Gaussian.GOEDecimationHalfLine
public import Gaussian.GOEDecimationProjection
public import Gaussian.GOEGUECountExponential
public import Gaussian.GOEGUEHalfLineVariance

/-! Adjacent-size decimation transfers the centered unitary count bound to
an individual GOE, and bounds the GOE local upper count separately. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set TauCeti
open scoped BigOperators

namespace LevyProbe

abbrev GoeDecimationPair (n : ℕ) := (Fin n → ℝ) × (Fin (n + 1) → ℝ)

def goeDecimationPairLaw (n : ℕ) : Measure (GoeDecimationPair n) :=
  (orderedGoeOscillatorLaw n).prod (orderedGoeOscillatorLaw (n + 1))

instance goeDecimationPairLaw_probability (n : ℕ) : IsProbabilityMeasure (goeDecimationPairLaw n) := by
  unfold goeDecimationPairLaw
  infer_instance

def goeDecimatedPair {n : ℕ} (p : GoeDecimationPair n) : Fin n → ℝ :=
  evenRankSubtuple (sortDistinctTuple ((tupleAppendEquiv n (n + 1)) p))

theorem measurable_goeDecimatedPair (n : ℕ) : Measurable (goeDecimatedPair (n := n)) :=
  ((measurable_evenRankSubtuple n).comp (measurable_sortDistinctTuple _)).comp
    (tupleAppendEquiv n (n + 1)).measurable

theorem ae_injective_goeDecimationPair {n : ℕ} (hn : 0 < n) :
    ∀ᵐ p : GoeDecimationPair n ∂goeDecimationPairLaw n,
      Function.Injective ((tupleAppendEquiv n (n + 1)) p) := by
  let e := tupleAppendEquiv n (n + 1)
  obtain ⟨a, b, he⟩ := map_orderedGoeOscillatorLaws_tupleAppend hn (Nat.succ_pos n)
  refine ae_of_ae_map (p := Function.Injective) e.measurable.aemeasurable ?_
  change ∀ᵐ x ∂((orderedGoeOscillatorLaw n).prod (orderedGoeOscillatorLaw (n + 1))).map e,
    Function.Injective x
  rw [he]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_injective_tuple_volume _)

theorem integral_goeDecimatedPair_count {n : ℕ} (hn : 0 < n)
    {s : Set ℝ} (hs : MeasurableSet s) (f : ℕ → ℝ) :
    (∫ p : GoeDecimationPair n, f (coordinateCount s (goeDecimatedPair p)) ∂goeDecimationPairLaw n) =
      ∫ y : Fin n → ℝ, f (coordinateCount s y) ∂gueOscillatorModel n := by
  let g (x : Fin n → ℝ) := f (coordinateCount s x)
  have hg : Measurable g := (Measurable.of_discrete (f := f)).comp (measurable_coordinateCount hs)
  have he : Measurable (fun z => g (evenRankSubtuple z)) := hg.comp (measurable_evenRankSubtuple n)
  have ht : Measurable (fun z => g (evenRankSubtuple (sortDistinctTuple z))) :=
    he.comp (measurable_sortDistinctTuple (n + (n + 1)))
  have hMap : (∫ y, g y ∂(orderedGoeSuperposition n).map evenRankSubtuple) =
      ∫ p, g (goeDecimatedPair p) ∂goeDecimationPairLaw n := by
    rw [integral_map (measurable_evenRankSubtuple n).aemeasurable hg.aestronglyMeasurable,
      orderedGoeSuperposition, integral_map (measurable_sortDistinctTuple _).aemeasurable he.aestronglyMeasurable,
      integral_map (tupleAppendEquiv n (n + 1)).measurable.aemeasurable ht.aestronglyMeasurable]
    rfl
  change (∫ p, g (goeDecimatedPair p) ∂goeDecimationPairLaw n) = _
  rw [← hMap]
  rw [map_orderedGoeSuperposition_evenRank hn,
    integral_map (measurable_sortDistinctTuple n).aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  have hAE : ∀ᵐ x ∂gueOscillatorModel n, Function.Injective x :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_injective_tuple_volume n)
  filter_upwards [hAE] with y hy
  simp only [g, (sortDistinctTuple_count_and_strictMono hy s).1]

private def negativeCountMoment (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x : Fin n → ℝ, Real.exp (t * ((coordinateCount (Iio 0) x : ℝ) - (n : ℝ) / 2))
    ∂orderedGoeOscillatorLaw n

private theorem one_le_negativeCountMoment {n : ℕ} (hn : 0 < n) (t : ℝ) :
    1 ≤ negativeCountMoment n t := by
  let μ := orderedGoeOscillatorLaw n
  let g (x : Fin n → ℝ) := (coordinateCount (Iio 0) x : ℝ)
  let c := (n : ℝ) / 2
  have hg : Integrable g μ := integrable_coordinateCount_test μ measurableSet_Iio measurable_id Nat.cast
  have hf : Integrable (fun x : Fin n → ℝ => Real.exp (t * (g x - c))) μ :=
    integrable_coordinateCount_test μ (s := Iio 0) measurableSet_Iio measurable_id
      (fun j => Real.exp (t * ((j : ℝ) - c)))
  have hLin : Integrable (fun x : Fin n → ℝ => t * (g x - c)) μ :=
    (hg.sub (integrable_const c)).const_mul t
  have h := integral_mono (hLin.add (integrable_const (1 : ℝ))) hf (fun x => Real.add_one_le_exp _)
  change (∫ x : Fin n → ℝ, t * (g x - c) + 1 ∂μ) ≤ negativeCountMoment n t at h
  rw [integral_add hLin (integrable_const _), integral_const_mul, integral_sub hg (integrable_const c),
    show (∫ x, g x ∂μ) = c from integral_coordinateCount_Iio_zero_orderedGoeOscillatorLaw hn] at h
  simpa [μ] using h

/-- Centered GOE exponential moments are controlled by the GUE negative-count variance. -/
theorem integral_exp_centered_coordinateCount_Iio_zero_orderedGoeOscillatorLaw_le
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : |2 * t| ≤ 1) :
    let A := hermiteRestrictionGram n (Iio 0)
    (∫ x : Fin n → ℝ, Real.exp (t * ((coordinateCount (Iio 0) x : ℝ) - (n : ℝ) / 2))
      ∂orderedGoeOscillatorLaw n) ≤ Real.exp (|t| / 2 + (2 * t) ^ 2 * (A * (1 - A)).trace) := by
  intro A
  let μ := goeDecimationPairLaw n
  let s := Iio (0 : ℝ)
  let f (j : ℕ) := Real.exp (t * ((j : ℝ) - (n : ℝ) / 2))
  let h (j : ℕ) := Real.exp (t * ((j : ℝ) - ((n + 1 : ℕ) : ℝ) / 2))
  let g (j : ℕ) := Real.exp ((2 * t) * ((j : ℝ) - (n : ℝ) / 2))
  have hIntF := integrable_coordinateCount_test (orderedGoeOscillatorLaw n) (s := s) measurableSet_Iio measurable_id f
  have hIntH := integrable_coordinateCount_test (orderedGoeOscillatorLaw (n + 1)) (s := s) measurableSet_Iio measurable_id h
  have hIntG : Integrable (fun p : GoeDecimationPair n => g (coordinateCount s (goeDecimatedPair p))) μ :=
    integrable_coordinateCount_test μ measurableSet_Iio (measurable_goeDecimatedPair n) g
  have hPair : (∫ p : GoeDecimationPair n, f (coordinateCount s p.1) * h (coordinateCount s p.2) ∂μ) =
      negativeCountMoment n t * negativeCountMoment (n + 1) t := by
    exact integral_prod_mul (fun x => f (coordinateCount s x)) (fun x => h (coordinateCount s x))
  have hPos : 0 ≤ negativeCountMoment n t := integral_nonneg fun _ => Real.exp_nonneg _
  have hBound : ∀ᵐ p : GoeDecimationPair n ∂μ,
      f (coordinateCount s p.1) * h (coordinateCount s p.2) ≤
        Real.exp (|t| / 2) * g (coordinateCount s (goeDecimatedPair p)) := by
    filter_upwards [ae_injective_goeDecimationPair hn] with p hp
    let x := (tupleAppendEquiv n (n + 1)) p
    obtain ⟨hCount, hMono⟩ := sortDistinctTuple_count_and_strictMono hp s
    obtain ⟨hLower, hUpper⟩ := coordinateCount_Iio_bounds_evenRankSubtuple hMono.monotone 0
    change 2 * coordinateCount s (goeDecimatedPair p) ≤ coordinateCount s (sortDistinctTuple x) at hLower
    change coordinateCount s (sortDistinctTuple x) ≤ 2 * coordinateCount s (goeDecimatedPair p) + 1 at hUpper
    rw [hCount, tupleAppendEquiv_apply, coordinateCount_append] at hLower hUpper
    let a : ℝ := coordinateCount s p.1
    let b : ℝ := coordinateCount s p.2
    let c : ℝ := coordinateCount s (goeDecimatedPair p)
    have hLo : 2 * c ≤ a + b := by
      dsimp [a, b, c]
      exact_mod_cast hLower
    have hHi : a + b ≤ 2 * c + 1 := by
      dsimp [a, b, c]
      exact_mod_cast hUpper
    have hErr : |a + b - 2 * c - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith only [hLo], by linarith only [hHi]⟩
    have hT : t * (a + b - 2 * c - 1 / 2) ≤ |t| / 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc
        _ ≤ |t| * (1 / 2) := mul_le_mul_of_nonneg_left hErr (abs_nonneg t)
        _ = _ := by ring
    unfold f h g
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    change t * (a - (n : ℝ) / 2) + t * (b - ((n + 1 : ℕ) : ℝ) / 2) ≤
      |t| / 2 + 2 * t * (c - (n : ℝ) / 2)
    push_cast
    linarith only [hT]
  have hIneq := integral_mono_ae (hIntF.mul_prod hIntH) (hIntG.const_mul _) hBound
  change (∫ p : GoeDecimationPair n, f (coordinateCount s p.1) * h (coordinateCount s p.2) ∂μ) ≤
    (∫ p : GoeDecimationPair n, Real.exp (|t| / 2) * g (coordinateCount s (goeDecimatedPair p)) ∂μ) at hIneq
  rw [hPair, integral_const_mul, integral_goeDecimatedPair_count hn measurableSet_Iio g] at hIneq
  have hGue := integral_exp_centered_coordinateCount_gueOscillatorModel_le n (s := s) measurableSet_Iio ht
  change _ ≤ Real.exp ((2 * t) ^ 2 * (A * (1 - A)).trace) at hGue
  have hTrace : A.trace = (n : ℝ) / 2 := trace_hermiteRestrictionGram_Iio_zero n
  have hGue' : (∫ x : Fin n → ℝ, g (coordinateCount s x) ∂gueOscillatorModel n) ≤
      Real.exp ((2 * t) ^ 2 * (A * (1 - A)).trace) := by
    unfold g
    rwa [← hTrace]
  calc
    _ = negativeCountMoment n t := rfl
    _ ≤ negativeCountMoment n t * negativeCountMoment (n + 1) t :=
      le_mul_of_one_le_right hPos (one_le_negativeCountMoment (Nat.succ_pos n) t)
    _ ≤ Real.exp (|t| / 2) * ∫ x : Fin n → ℝ, g (coordinateCount s x) ∂gueOscillatorModel n := hIneq
    _ ≤ _ := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left hGue' (Real.exp_pos _).le

/-- The orthogonal local count moment is controlled by a unitary count of the same interval. -/
theorem integral_two_rpow_half_coordinateCount_orderedGoeOscillatorLaw_le {n : ℕ} (hn : 0 < n)
    (a b : ℝ) :
    (∫ x : Fin n → ℝ, Real.exp ((Real.log 2 / 2) * (coordinateCount (Icc a b) x : ℝ))
      ∂orderedGoeOscillatorLaw n) ≤
      Real.exp (Real.log 2 / 2 + (hermiteRestrictionGram n (Icc a b)).trace) := by
  let μ := goeDecimationPairLaw n
  let s := Icc a b
  let f (j : ℕ) := Real.exp ((Real.log 2 / 2) * (j : ℝ))
  let g (j : ℕ) := (2 : ℝ) ^ j
  have hf : Integrable (fun p : GoeDecimationPair n => f (coordinateCount s p.1)) μ :=
    integrable_coordinateCount_test μ measurableSet_Icc measurable_fst f
  have hg : Integrable (fun p : GoeDecimationPair n => g (coordinateCount s (goeDecimatedPair p))) μ :=
    integrable_coordinateCount_test μ measurableSet_Icc (measurable_goeDecimatedPair n) g
  have hPoint : ∀ᵐ p : GoeDecimationPair n ∂μ,
      f (coordinateCount s p.1) ≤ Real.exp (Real.log 2 / 2) * g (coordinateCount s (goeDecimatedPair p)) := by
    filter_upwards [ae_injective_goeDecimationPair hn] with p hp
    obtain ⟨hCount, hMono⟩ := sortDistinctTuple_count_and_strictMono hp s
    have hUp := coordinateCount_le_twice_evenRankSubtuple_add_one hMono.monotone a b
    change coordinateCount s (sortDistinctTuple ((tupleAppendEquiv n (n + 1)) p)) ≤
      2 * coordinateCount s (goeDecimatedPair p) + 1 at hUp
    rw [hCount, tupleAppendEquiv_apply, coordinateCount_append] at hUp
    have hBound : (coordinateCount s p.1 : ℝ) ≤ 2 * (coordinateCount s (goeDecimatedPair p) : ℝ) + 1 := by
      exact_mod_cast (Nat.le_add_right _ (coordinateCount s p.2)).trans hUp
    unfold f g
    rw [← Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
      Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    have hlog : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hBound hlog]
  have hI := integral_mono_ae hf (hg.const_mul _) hPoint
  change (∫ p : GoeDecimationPair n, f (coordinateCount s p.1) ∂μ) ≤
    ∫ p : GoeDecimationPair n, Real.exp (Real.log 2 / 2) * g (coordinateCount s (goeDecimatedPair p)) ∂μ at hI
  rw [integral_const_mul, integral_goeDecimatedPair_count hn measurableSet_Icc g] at hI
  have hFst : (∫ p : GoeDecimationPair n, f (coordinateCount s p.1) ∂μ) =
      ∫ x, f (coordinateCount s x) ∂orderedGoeOscillatorLaw n := by
    unfold μ goeDecimationPairLaw
    rw [integral_fun_fst (fun x : Fin n → ℝ => f (coordinateCount s x)), probReal_univ, one_smul]
  rw [hFst] at hI
  refine hI.trans ?_
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold g
  rw [integral_gueOscillatorModel]
  exact integral_two_pow_coordinateCount_gueOscillatorDensity_le n measurableSet_Icc

end LevyProbe
