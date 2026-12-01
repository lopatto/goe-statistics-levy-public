module

public import Gaussian.GOESuperposition
public import Gaussian.GOEDecimationGeometry
import Gaussian.GOEMeasureNormalize

/-! The even-rank marginal of the Gaussian orthogonal superposition. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- Selecting the even ranks of a finite tuple is measurable. -/
theorem measurable_evenRankSubtuple (n : ℕ) : Measurable (evenRankSubtuple (n := n)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem measurable_oddRankSubtuple (n : ℕ) : Measurable (oddRankSubtuple (n := n)) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem goeOscillatorWeight_nonneg_of_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) :
    0 ≤ goeOscillatorWeight x := by
  rw [goeOscillatorWeight_eq_vandermondeGaussians]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
    (vandermonde_det_nonneg_of_monotone hx)

private theorem goeSuperpositionWeight_eq_split {n : ℕ} (x : Fin (n+(n+1)) → ℝ) :
    goeSuperpositionWeight x = (2 : ℝ)^n * goeOscillatorWeight (evenRankSubtuple x) *
      goeOscillatorWeight (oddRankSubtuple x) := by
  rw [goeSuperpositionWeight, prod_rankParity, goeOscillatorWeight_eq_vandermondeGaussians,
    goeOscillatorWeight_eq_vandermondeGaussians]
  ring

private theorem measurable_goeSuperpositionWeight (n : ℕ) : Measurable (goeSuperpositionWeight (n := n)) := by
  change Measurable (fun z : Fin (n+(n+1)) → ℝ => goeSuperpositionWeight z)
  simp_rw [goeSuperpositionWeight_eq_split]
  exact (((measurable_goeOscillatorWeight n).comp (measurable_evenRankSubtuple n)).const_mul _).mul
    ((measurable_goeOscillatorWeight (n+1)).comp (measurable_oddRankSubtuple n))

private theorem gaussianSquaredVandermondeWeight_eq_sq {n : ℕ} (y : Fin n → ℝ) :
    gaussianSquaredVandermondeWeight y = goeOscillatorWeight y ^ 2 := by
  rw [goeOscillatorWeight_eq_vandermondeGaussians]
  rfl

private theorem lintegral_oddCuts_oscillatorWeight {n : ℕ} {y : Fin n → ℝ} (hy : Monotone y) :
    (∫⁻ a : Fin (n+1) → ℝ, ENNReal.ofReal (goeOscillatorWeight a)
      ∂(Measure.pi fun i => (volume : Measure ℝ).restrict (decimationInterval y i))) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * goeOscillatorWeight y) := by
  let s (i : Fin (n+1)) := decimationInterval y i
  let μ := Measure.pi fun i => (volume : Measure ℝ).restrict (s i)
  have hInt : Integrable (goeOscillatorWeight (n := n+1)) μ := by
    change Integrable (fun z : Fin (n+1) → ℝ => goeOscillatorWeight z) μ
    simp_rw [goeOscillatorWeight_eq_vandermondeGaussians]
    exact integrable_vandermondeGaussian_pi_restrict s
  have hNonneg : 0 ≤ᵐ[μ] goeOscillatorWeight (n := n+1) := by
    have hm : (volume : Measure (Fin (n+1) → ℝ)).restrict (univ.pi s) = μ := by
      rw [volume_pi, Measure.restrict_pi_pi]
    rw [← hm]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun i => measurableSet_decimationInterval y i))] with a ha
    have hCut : ∀ i, a i ∈ decimationInterval y i := fun i => ha i (Set.mem_univ i)
    have he := (forall_mem_decimationInterval_iff y a).mp hCut
    exact goeOscillatorWeight_nonneg_of_monotone (Fin.strictMono_iff_lt_succ.mpr
      (fun j => (he j).1.trans_lt (he j).2)).monotone
  change (∫⁻ a, ENNReal.ofReal (goeOscillatorWeight a) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
  congr 1
  simp_rw [goeOscillatorWeight_eq_vandermondeGaussians]
  exact (integral_decimationIntervals_vandermonde hy).trans (by ring)

private def rankInterlacingDomain (n : ℕ) : Set ((Fin n → ℝ) × (Fin (n+1) → ℝ)) :=
  {p | p.1 ∈ Rigidity.chamber n ∧ ∀ i, p.2 i ∈ decimationInterval p.1 i}

private theorem measurableSet_rankInterlacingDomain (n : ℕ) : MeasurableSet (rankInterlacingDomain n) := by
  let X := (Fin n → ℝ) × (Fin (n+1) → ℝ)
  have he : rankInterlacingDomain n = Prod.fst ⁻¹' (Rigidity.chamber n) ∩ ⋂ j : Fin n,
      {p : X | p.2 j.castSucc ≤ p.1 j ∧ p.1 j < p.2 j.succ} := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1, Set.mem_iInter.mpr ((forall_mem_decimationInterval_iff p.1 p.2).mp hp.2)⟩
    · intro hp
      exact ⟨hp.1, (forall_mem_decimationInterval_iff p.1 p.2).mpr (Set.mem_iInter.mp hp.2)⟩
  rw [he]
  refine ((Rigidity.isOpen_chamber n).measurableSet.preimage measurable_fst).inter (MeasurableSet.iInter fun j => ?_)
  have hY : Measurable (fun p : X => p.1 j) := (measurable_pi_apply j).comp measurable_fst
  have hL : Measurable (fun p : X => p.2 j.castSucc) := (measurable_pi_apply j.castSucc).comp measurable_snd
  have hR : Measurable (fun p : X => p.2 j.succ) := (measurable_pi_apply j.succ).comp measurable_snd
  exact (measurableSet_le hL hY).inter (measurableSet_lt hY hR)

private theorem lintegral_evenRank_superpositionWeight (n : ℕ) {T : (Fin n → ℝ) → ℝ≥0∞} (hT : Measurable T) :
    (∫⁻ x in Rigidity.chamber (n+(n+1)), ENNReal.ofReal (goeSuperpositionWeight x) * T (evenRankSubtuple x)) =
      ENNReal.ofReal ((2 : ℝ)^n * Real.sqrt (2 * Real.pi)) *
        ∫⁻ y in Rigidity.chamber n, ENNReal.ofReal (gaussianSquaredVandermondeWeight y) * T y := by
  let X := (Fin n → ℝ) × (Fin (n+1) → ℝ)
  let m : Measure X := (volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin (n+1) → ℝ))
  let D := rankInterlacingDomain n
  let A (y : Fin n → ℝ) := ENNReal.ofReal ((2 : ℝ)^n * goeOscillatorWeight y) * T y
  let B (a : Fin (n+1) → ℝ) := ENNReal.ofReal (goeOscillatorWeight a)
  let k (p : X) := A p.1 * B p.2
  have hA : Measurable A := ((measurable_goeOscillatorWeight n).const_mul _).ennreal_ofReal.mul hT
  have hB : Measurable B := (measurable_goeOscillatorWeight (n+1)).ennreal_ofReal
  have hk : Measurable k := (hA.comp measurable_fst).mul (hB.comp measurable_snd)
  have hD : MeasurableSet D := measurableSet_rankInterlacingDomain n
  have hT' : Measurable (fun y => ENNReal.ofReal (gaussianSquaredVandermondeWeight y) * T y) := by
    simp_rw [gaussianSquaredVandermondeWeight_eq_sq]
    exact ((measurable_goeOscillatorWeight n).pow_const 2).ennreal_ofReal.mul hT
  let S := Rigidity.chamber (n+(n+1))
  let W (x : Fin (n+(n+1)) → ℝ) := ENNReal.ofReal (goeSuperpositionWeight x) * T (evenRankSubtuple x)
  have hs : MeasurableSet S := (Rigidity.isOpen_chamber _).measurableSet
  change (∫⁻ x in S, W x) = _
  rw [← lintegral_indicator hs, ← (measurePreserving_rankParityMerge n).lintegral_comp_emb
    (rankParityMerge n).measurableEmbedding (S.indicator W)]
  have hPull : (∫⁻ p, S.indicator W (rankParityMerge n p) ∂m) = ∫⁻ p, D.indicator k p ∂m := by
    apply lintegral_congr_ae
    have ht : ∀ᵐ p ∂m, Function.Injective (rankParityMerge n p) :=
      (measurePreserving_rankParityMerge n).quasiMeasurePreserving.ae (ae_injective_tuple_volume _)
    filter_upwards [ht] with p hp
    have hmem : rankParityMerge n p ∈ S ↔ p ∈ D := by
      change StrictMono (rankParityMerge n p) ↔ StrictMono p.1 ∧ ∀ i, p.2 i ∈ decimationInterval p.1 i
      simpa only [evenRankSubtuple_rankParityMerge, oddRankSubtuple_rankParityMerge] using
        strictMono_iff_rank_interlacing hp
    by_cases hd : p ∈ D
    · have hn : 0 ≤ goeOscillatorWeight p.1 := goeOscillatorWeight_nonneg_of_monotone
        (show StrictMono p.1 from hd.1).monotone
      rw [indicator_of_mem (hmem.mpr hd), indicator_of_mem hd]
      unfold W k A B
      rw [goeSuperpositionWeight_eq_split, evenRankSubtuple_rankParityMerge, oddRankSubtuple_rankParityMerge,
        ENNReal.ofReal_mul (mul_nonneg (by positivity) hn)]
      ac_rfl
    · rw [indicator_of_notMem (fun h => hd (hmem.mp h)), indicator_of_notMem hd]
  rw [hPull, lintegral_prod _ (hk.indicator hD).aemeasurable, ← lintegral_const_mul _ hT',
    ← lintegral_indicator (Rigidity.isOpen_chamber n).measurableSet]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ Rigidity.chamber n
  · let s (i : Fin (n+1)) := decimationInterval y i
    have hbox : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi (fun i => measurableSet_decimationInterval y i)
    have hFiber (a : Fin (n+1) → ℝ) : D.indicator k (y,a) = (univ.pi s).indicator (fun a => A y * B a) a := by
      have hmem : (y,a) ∈ D ↔ a ∈ univ.pi s := by
        simp [D, rankInterlacingDomain, hy, s]
      by_cases hz : a ∈ univ.pi s
      · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz]
      · rw [indicator_of_notMem (fun h => hz (hmem.mp h)), indicator_of_notMem hz]
    simp_rw [hFiber]
    rw [lintegral_indicator hbox, lintegral_const_mul _ hB, volume_pi, Measure.restrict_pi_pi,
      lintegral_oddCuts_oscillatorWeight (show StrictMono y from hy).monotone, indicator_of_mem hy]
    unfold A
    have hw := goeOscillatorWeight_nonneg_of_monotone (show StrictMono y from hy).monotone
    rw [gaussianSquaredVandermondeWeight_eq_sq, pow_two, ENNReal.ofReal_mul hw,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)^n), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)^n)]
    ac_rfl
  · have hz (a : Fin (n+1) → ℝ) : (y,a) ∉ D := fun h => hy h.1
    simp [indicator_of_notMem, hz, hy]

/-- The exact even-rank projection of the unnormalized superposition law is a scalar multiple
of the raw ordered unitary law. -/
theorem map_evenRankSubtuple_withDensity_goeSuperpositionWeight (n : ℕ) :
    ((volume.restrict (Rigidity.chamber (n+(n+1)))).withDensity
      (fun x => ENNReal.ofReal (goeSuperpositionWeight x))).map evenRankSubtuple =
        ENNReal.ofReal ((2 : ℝ)^n * Real.sqrt (2 * Real.pi)) • orderedGueUnnormalized n := by
  apply Measure.ext_of_lintegral
  intro T hT
  have hm : Measurable (fun x => T (evenRankSubtuple (n := n) x)) := hT.comp (measurable_evenRankSubtuple n)
  have hG : Measurable (fun y : Fin n → ℝ => ENNReal.ofReal (gaussianSquaredVandermondeWeight y)) := by
    simp_rw [gaussianSquaredVandermondeWeight_eq_sq]
    exact ((measurable_goeOscillatorWeight n).pow_const 2).ennreal_ofReal
  rw [MeasureTheory.lintegral_map hT (measurable_evenRankSubtuple n),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_goeSuperpositionWeight n).ennreal_ofReal hm,
    lintegral_smul_measure, orderedGueUnnormalized, lintegral_withDensity_eq_lintegral_mul _ hG hT]
  simpa only [smul_eq_mul, Pi.mul_apply] using lintegral_evenRank_superpositionWeight n hT

/-- Forrester–Rains decimation on the manuscript normalization. The even ranks of the ordered
superposition of independent oscillator GOEs of sizes `n` and `n+1` have the ordered Gaussian
unitary oscillator law. -/
theorem map_orderedGoeSuperposition_evenRank {n : ℕ} (hn : 0 < n) :
    (orderedGoeSuperposition n).map evenRankSubtuple = (gueOscillatorModel n).map sortDistinctTuple := by
  have : IsProbabilityMeasure ((orderedGoeSuperposition n).map evenRankSubtuple) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_evenRankSubtuple n).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((gueOscillatorModel n).map sortDistinctTuple) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sortDistinctTuple n).aemeasurable).2 inferInstance
  obtain ⟨c, hc⟩ := orderedGoeSuperposition_eq_smul_density hn
  obtain ⟨d, hd⟩ := map_gueOscillatorModel_sort_eq_smul n
  have he : (orderedGoeSuperposition n).map evenRankSubtuple =
      (c * ENNReal.ofReal ((2 : ℝ)^n * Real.sqrt (2 * Real.pi))) • orderedGueUnnormalized n := by
    rw [hc, Measure.map_smul _ (measurable_evenRankSubtuple n).aemeasurable,
      map_evenRankSubtuple_withDensity_goeSuperpositionWeight, smul_smul]
  exact probabilityMeasure_eq_of_smul_same he hd

end LevyProbe
