module

public import Gaussian.GOEDecimationProjection
public import Gaussian.GOEDecimationCountTransport
public import Gaussian.GOECompact
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Compact unfolded GOE count moments from finite Gaussian decimation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

private def countMomentConstant (k : ℕ) : ℝ :=
  (2 / Real.log 2)^k * (k.factorial : ℝ) * 2

private theorem countMomentConstant_nonneg (k : ℕ) : 0 ≤ countMomentConstant k := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold countMomentConstant
  positivity

private theorem pow_twice_add_one_le_countMomentConstant (k q : ℕ) :
    (2 * (q : ℝ) + 1)^k ≤ countMomentConstant k * (2 : ℝ)^q := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x := ((q+1 : ℕ) : ℝ) * Real.log 2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hcoef : 0 ≤ (2 : ℝ) / Real.log 2 := div_nonneg (by norm_num) hlog.le
  have hs : (2 / Real.log 2) * x = 2 * ((q+1 : ℕ) : ℝ) := by
    dsimp [x]
    field_simp
  have hp : x^k ≤ Real.exp x * (k.factorial : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp (Real.pow_div_factorial_le_exp x hx k)
  have he : Real.exp x = (2 : ℝ)^(q+1) := by
    dsimp [x]
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  calc
    _ ≤ ((2 / Real.log 2) * x)^k := pow_le_pow_left₀ (by positivity) (by rw [hs]; push_cast; linarith) _
    _ = (2 / Real.log 2)^k * x^k := mul_pow ..
    _ ≤ (2 / Real.log 2)^k * (Real.exp x * (k.factorial : ℝ)) := mul_le_mul_of_nonneg_left hp (pow_nonneg hcoef _)
    _ = _ := by rw [he, pow_succ]; unfold countMomentConstant; ring

private theorem measurable_coordCount_pow {X : Type*} [MeasurableSpace X] {n : ℕ}
    {s : Set ℝ} (hs : MeasurableSet s) {f : X → Fin n → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (fun x => (coordinateCount s (f x) : ℝ)^k) :=
  ((Measurable.of_discrete (f := fun q : ℕ => (q : ℝ))).comp ((measurable_coordinateCount hs).comp hf)).pow_const k

private theorem integrable_coordCount_pow {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set ℝ} (hs : MeasurableSet s)
    {f : X → Fin n → ℝ} (hf : Measurable f) (k : ℕ) :
    Integrable (fun x => (coordinateCount s (f x) : ℝ)^k) μ := by
  apply (integrable_const ((n : ℝ)^k)).mono' (measurable_coordCount_pow hs hf k).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast coordinateCount_le s (f x)) _

private theorem measurable_two_pow_coordCount {n : ℕ} {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun x : Fin n → ℝ => (2 : ℝ)^coordinateCount s x) :=
  (Measurable.of_discrete (f := fun q : ℕ => (2 : ℝ)^q)).comp (measurable_coordinateCount hs)

private theorem integrable_two_pow_coordCount {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) [IsFiniteMeasure μ] {s : Set ℝ} (hs : MeasurableSet s)
    {f : X → Fin n → ℝ} (hf : Measurable f) : Integrable (fun x => (2 : ℝ)^coordinateCount s (f x)) μ := by
  apply (integrable_const ((2 : ℝ)^n)).mono' ((measurable_two_pow_coordCount hs).comp hf).aestronglyMeasurable
  filter_upwards with x
  change ‖(2 : ℝ)^coordinateCount s (f x)‖ ≤ (2 : ℝ)^n
  rw [Real.norm_of_nonneg (pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (coordinateCount s (f x)))]
  exact pow_le_pow_right₀ (by norm_num) (coordinateCount_le s (f x))

private theorem unfoldedCount_moment_le_gue_count {n : ℕ} (hn : 0 < n) (R : ℝ) (k : ℕ) :
    let s := Icc (-(goeHermiteMicroscopicScale n * R)) (goeHermiteMicroscopicScale n * R)
    (∫ x, (unfoldedEigenvalueCount x R : ℝ)^k ∂goe n) ≤
      countMomentConstant k * ∫ x : Fin n → ℝ, (2 : ℝ)^coordinateCount s x ∂(gueOscillatorModel n) := by
  let s := Icc (-(goeHermiteMicroscopicScale n * R)) (goeHermiteMicroscopicScale n * R)
  have hs : MeasurableSet s := measurableSet_Icc
  let C := countMomentConstant k
  let X := (Fin n → ℝ) × (Fin (n+1) → ℝ)
  let μ := (orderedGoeOscillatorLaw n).prod (orderedGoeOscillatorLaw (n+1))
  let e := tupleAppendEquiv n (n+1)
  let f (x : Fin n → ℝ) := (coordinateCount s x : ℝ)^k
  let g (x : Fin n → ℝ) := (2 : ℝ)^coordinateCount s x
  let γ (p : X) := evenRankSubtuple (sortDistinctTuple (e p))
  have hf : Measurable f := measurable_coordCount_pow hs measurable_id k
  have hg : Measurable g := measurable_two_pow_coordCount hs
  have hγ : Measurable γ := ((measurable_evenRankSubtuple n).comp (measurable_sortDistinctTuple _)).comp e.measurable
  have hFst : (∫ p : X, f p.1 ∂μ) = ∫ x, f x ∂(orderedGoeOscillatorLaw n) := by
    rw [integral_fun_fst, probReal_univ, one_smul]
  have hMap : (∫ p, g (γ p) ∂μ) =
      ∫ y, g y ∂((orderedGoeSuperposition n).map evenRankSubtuple) := by
    have h₁ : Measurable (fun z => g (evenRankSubtuple z)) := hg.comp (measurable_evenRankSubtuple n)
    have h₂ : Measurable (fun z => g (evenRankSubtuple (sortDistinctTuple z))) := h₁.comp (measurable_sortDistinctTuple _)
    rw [integral_map (measurable_evenRankSubtuple n).aemeasurable hg.aestronglyMeasurable,
      orderedGoeSuperposition, integral_map (measurable_sortDistinctTuple _).aemeasurable h₁.aestronglyMeasurable,
      integral_map e.measurable.aemeasurable h₂.aestronglyMeasurable]
  have hGue : (∫ y, g y ∂((orderedGoeSuperposition n).map evenRankSubtuple)) =
      ∫ y, g y ∂(gueOscillatorModel n) := by
    rw [map_orderedGoeSuperposition_evenRank hn,
      integral_map (measurable_sortDistinctTuple n).aemeasurable hg.aestronglyMeasurable]
    apply integral_congr_ae
    have hAE : ∀ᵐ x ∂(gueOscillatorModel n), Function.Injective x :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_injective_tuple_volume n)
    filter_upwards [hAE] with y hy
    unfold g
    rw [(sortDistinctTuple_count_and_strictMono hy s).1]
  have hAE : ∀ᵐ p ∂μ, Function.Injective (e p) := by
    obtain ⟨a, b, he⟩ := map_orderedGoeOscillatorLaws_tupleAppend hn (Nat.succ_pos n)
    refine ae_of_ae_map (p := Function.Injective) e.measurable.aemeasurable ?_
    change ∀ᵐ x ∂μ.map e, Function.Injective x
    rw [he]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_injective_tuple_volume _)
  have hIneq : ∀ᵐ p : X ∂μ, f p.1 ≤ C * g (γ p) := by
    filter_upwards [hAE] with p hp
    obtain ⟨hCount, hMono⟩ := sortDistinctTuple_count_and_strictMono hp s
    have hCombined : coordinateCount s p.1 ≤ coordinateCount s (e p) := by
      rw [tupleAppendEquiv_apply, coordinateCount_append]
      omega
    have hBound := coordinateCount_le_twice_evenRankSubtuple_add_one hMono.monotone
      (-(goeHermiteMicroscopicScale n * R)) (goeHermiteMicroscopicScale n * R)
    have he : coordinateCount s p.1 ≤ 2 * coordinateCount s (γ p) + 1 :=
      hCombined.trans (hCount ▸ hBound)
    unfold f g C
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast he) _).trans
      (pow_twice_add_one_le_countMomentConstant k (coordinateCount s (γ p)))
  change _ ≤ C * ∫ x, g x ∂(gueOscillatorModel n)
  rw [← integral_coordinateCount_pow_orderedGoeOscillatorLaw hn R k, ← hFst]
  calc
    _ ≤ ∫ p, C * g (γ p) ∂μ := integral_mono_ae
      (integrable_coordCount_pow μ hs measurable_fst k)
      ((integrable_two_pow_coordCount μ hs hγ).const_mul C) hIneq
    _ = _ := by rw [integral_const_mul, hMap, hGue]

/-- `universalityperturbation3`: every compact unfolded GOE count has all moments uniformly bounded. -/
theorem unfoldedCount_moment_bound_unconditional {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 0 < k) :
    ∃ C ≥ 0, ∀ n ≥ k, (∫ x, (unfoldedEigenvalueCount x R : ℝ)^k ∂goe n) ≤ C := by
  let B := countMomentConstant k * Real.exp (32 * R * TauCeti.hermiteFunction 0 0 ^ 2 * Real.pi)
  have hB : 0 ≤ B := mul_nonneg (countMomentConstant_nonneg _) (Real.exp_nonneg _)
  have hEv : ∀ᶠ n : ℕ in atTop, (∫ x, (unfoldedEigenvalueCount x R : ℝ)^k ∂goe n) ≤ B := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_integral_two_pow_coordinateCount_gueOscillatorDensity_le hR.le]
      with n hn hN
    refine (unfoldedCount_moment_le_gue_count hn R k).trans ?_
    rw [integral_gueOscillatorModel]
    exact mul_le_mul_of_nonneg_left hN (countMomentConstant_nonneg _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  refine ⟨max B ((N : ℝ)^k), hB.trans (le_max_left ..), ?_⟩
  intro n hn
  by_cases hn' : N ≤ n
  · exact (hN n hn').trans (le_max_left ..)
  · have hgt : n ≤ N := (lt_of_not_ge hn').le
    rw [← integral_coordinateCount_pow_orderedGoeOscillatorLaw (hk.trans_le hn) R k]
    let s := Icc (-(goeHermiteMicroscopicScale n * R)) (goeHermiteMicroscopicScale n * R)
    have hOne : (∫ _ : Fin n → ℝ, (N : ℝ)^k ∂(orderedGoeOscillatorLaw n)) = (N : ℝ)^k := by simp
    rw [← hOne]
    refine (integral_mono (integrable_coordCount_pow (orderedGoeOscillatorLaw n) measurableSet_Icc measurable_id k)
      (integrable_const _) (fun x => ?_)).trans (by rw [hOne]; exact le_max_right ..)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (coordinateCount_le s x).trans hgt) _

/-- `universalityperturbation3`: the compact GOE factorial bound. -/
theorem goeCompactBound_unconditional : GOECompactBound := by
  apply goeCompactBound_of_unfoldedCount_moments
  intro R hR k hk
  exact unfoldedCount_moment_bound_unconditional hR hk

/-- The even-size compact GOE bound used in the Section 3 reduction. -/
theorem evenGOECompactBound_unconditional : EvenGOECompactBound := by
  intro k hk F hF hsupp hnonneg
  obtain ⟨C, hC⟩ := goeCompactBound_unconditional k hk F hF hsupp hnonneg
  refine ⟨C, fun n hn _ => ?_⟩
  simpa only [factorialTest, sub_zero] using hC n hn

end LevyProbe
