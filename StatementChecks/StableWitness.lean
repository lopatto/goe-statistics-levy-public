module

public import CanonicalDefinitions
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Exponent

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped Topology NNReal

namespace LevyProbe.StatementChecks

private theorem stableScale_pos {α : ℝ} (hα : α ∈ Ioo 0 2) : 0 < stableScale α := by
  apply Real.rpow_pos_of_pos
  apply div_pos Real.pi_pos
  have hAngle₀ : 0 < Real.pi * α / 2 :=
    div_pos (mul_pos Real.pi_pos hα.1) (by norm_num)
  have hAngleπ : Real.pi * α / 2 < Real.pi := by
    have h := mul_lt_mul_of_pos_left hα.2 Real.pi_pos
    linarith
  exact mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hAngle₀ hAngleπ))
    (Real.Gamma_pos_of_pos hα.1)

private def stableNNScale {α : ℝ} (hα : α ∈ Ioo 0 2) : ℝ≥0 :=
  ⟨stableScale α, (stableScale_pos hα).le⟩

private theorem coe_stableNNScale {α : ℝ} (hα : α ∈ Ioo 0 2) :
    (stableNNScale hα : ℝ) = stableScale α := rfl

private def symmetricStable (α : ℝ) (hα : α ∈ Ioo 0 2) : Measure ℝ :=
  stableMeasure α 0 (stableNNScale hα) 0

private theorem symmetricStable_characteristic
    {α : ℝ} (hα : α ∈ Ioo 0 2) (s : ℝ≥0) (t : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂(stableMeasure α 0 s 0)) =
      (Real.exp (-((s : ℝ) ^ α * |t| ^ α)) : ℂ) := by
  have hex : stableCharacteristicExponent α 0 ((s : ℝ) * t) =
      ((-|((s : ℝ) * t)| ^ α : ℝ) : ℂ) :=
    Complex.ext
      (by simp [stableCharacteristicExponent_re hα.1.ne'])
      (by rw [stableCharacteristicExponent_im_eq_mul]; simp)
  have h := charFun_stableMeasure (α := α) (β := 0) ⟨hα.1, hα.2.le⟩ (by simp) s 0 t
  rw [hex, charFun_apply_real] at h
  have hI (x : ℝ) : Complex.I * (t : ℂ) * (x : ℂ) = (t : ℂ) * (x : ℂ) * Complex.I := by
    ring
  simp_rw [hI]
  rw [h]
  simp only [zero_mul, Complex.ofReal_zero, zero_add, ← Complex.ofReal_exp]
  rw [abs_mul, abs_of_nonneg s.coe_nonneg, Real.mul_rpow s.coe_nonneg (abs_nonneg t)]

private theorem symmetricStable_isStable {α : ℝ} (hα : α ∈ Ioo 0 2) :
    IsStableLaw α (stableScale α) (symmetricStable α hα) := by
  refine ⟨isProbabilityMeasure_stableMeasure ⟨hα.1, hα.2.le⟩ (by simp) _ _, ?_⟩
  intro t
  simpa only [symmetricStable, coe_stableNNScale, Real.rpow_eq_pow, ← neg_mul] using
    symmetricStable_characteristic hα (stableNNScale hα) t

private theorem symmetricStable_map_neg {α : ℝ} (hα : α ∈ Ioo 0 2) :
    (symmetricStable α hα).map Neg.neg = symmetricStable α hα := by
  simpa only [symmetricStable, neg_zero] using stableMeasure_map_neg α 0 (stableNNScale hα) 0

/-- Turn the strict-tail limits into two-sided bounds on closed tails, including bounded
thresholds. -/
private theorem symmetricStable_tail_bounds {α : ℝ} (hα : α ∈ Ioo 0 2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t : ℝ, 0 ≤ t →
      c₁ / (|t| + 1) ^ α ≤ (symmetricStable α hα).real {x | |x| ≥ t} ∧
      (symmetricStable α hα).real {x | |x| ≥ t} ≤ c₂ / (|t| + 1) ^ α := by
  let μ := symmetricStable α hα
  let : IsProbabilityMeasure μ := (symmetricStable_isStable hα).1
  let q := stableTailConstant α * (stableScale α) ^ α
  have hq : 0 < q := mul_pos (stableTailConstant_pos hα)
    (Real.rpow_pos_of_pos (stableScale_pos hα) _)
  have hright : Tendsto (fun t : ℝ => t ^ α * μ.real (Ioi t)) atTop (𝓝 q) := by
    simpa only [μ, q, symmetricStable, coe_stableNNScale, add_zero, mul_one] using
      tendsto_rpow_mul_stableMeasure_real_Ioi (β := 0)
        (s := stableNNScale hα) (m := 0) hα (by simp)
  have hleft : Tendsto (fun t : ℝ => t ^ α * μ.real (Iio (-t))) atTop (𝓝 q) := by
    simpa only [μ, q, symmetricStable, coe_stableNNScale, sub_zero, mul_one] using
      tendsto_rpow_mul_stableMeasure_real_Iio_neg (β := 0)
        (s := stableNNScale hα) (m := 0) hα (by simp)
  rcases eventually_atTop.1 (hright.eventually (Ioo_mem_nhds
    (show q / 2 < q by linarith) (show q < 2 * q by linarith))) with ⟨R₁, hR₁⟩
  rcases eventually_atTop.1 (hleft.eventually (eventually_lt_nhds
    (show q < 2 * q by linarith))) with ⟨R₂, hR₂⟩
  let R := max 1 (max R₁ R₂)
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < 2 * R := by linarith
  have hr₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hr₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hsmallPos : 0 < μ.real (Ioi (2 * R)) := by
    have ht := (hR₁ (2 * R) (hr₁.trans (by linarith))).1
    exact pos_of_mul_pos_right (by linarith) (Real.rpow_nonneg hRpos.le _)
  refine ⟨min (q / 2) (μ.real (Ioi (2 * R))), max (4 * q * (3 : ℝ) ^ α) ((2 * R + 1) ^ α),
    lt_min (by linarith) hsmallPos, ?_, ?_⟩
  · exact (Real.rpow_pos_of_pos (by linarith) α).trans_le (le_max_right _ _)
  intro t ht
  rw [abs_of_nonneg ht]
  have hp : 0 < (t + 1) ^ α := Real.rpow_pos_of_pos (by linarith) _
  have hpowOne : 1 ≤ (t + 1) ^ α := Real.one_le_rpow (by linarith) hα.1.le
  let tail : Set ℝ := {x | |x| ≥ t}
  have htailNonneg : 0 ≤ μ.real tail := measureReal_nonneg
  change _ / (t + 1) ^ α ≤ μ.real tail ∧ μ.real tail ≤ _ / (t + 1) ^ α
  rw [div_le_iff₀ hp, le_div_iff₀ hp]
  by_cases hlarge : 2 * R ≤ t
  · have hrightSub : Ioi t ⊆ tail := by
      intro x hx
      exact hx.le.trans (le_abs_self x)
    have hLower : q / 2 ≤ μ.real tail * (t + 1) ^ α := calc
      q / 2 ≤ t ^ α * μ.real (Ioi t) := (hR₁ t (hr₁.trans (by linarith))).1.le
      _ ≤ (t + 1) ^ α * μ.real tail := mul_le_mul
        (Real.rpow_le_rpow ht (by linarith) hα.1.le)
        (measureReal_mono hrightSub) measureReal_nonneg hp.le
      _ = μ.real tail * (t + 1) ^ α := mul_comm _ _
    let u := t / 2
    have huR : R ≤ u := by dsimp [u]; linarith
    have huPos : 0 < u := by linarith
    have huLt : u < t := by dsimp [u]; linarith
    have hsplit : tail ⊆ Ioi u ∪ Iio (-u) := by
      intro x hx
      change t ≤ |x| at hx
      rcases le_total 0 x with hx₀ | hx₀
      · exact Or.inl (huLt.trans_le (by simpa [abs_of_nonneg hx₀] using hx))
      · exact Or.inr (by rw [abs_of_nonpos hx₀] at hx; change x < -u; linarith)
    have hUpper : μ.real tail * (t + 1) ^ α ≤ 4 * q * (3 : ℝ) ^ α := calc
      μ.real tail * (t + 1) ^ α
          ≤ (μ.real (Ioi u) + μ.real (Iio (-u))) * (3 * u) ^ α := by
        apply mul_le_mul
        · exact (measureReal_mono hsplit).trans (measureReal_union_le _ _)
        · apply Real.rpow_le_rpow (by linarith) ?_ hα.1.le
          dsimp [u]
          linarith
        · exact hp.le
        · exact add_nonneg measureReal_nonneg measureReal_nonneg
      _ = (u ^ α * μ.real (Ioi u) + u ^ α * μ.real (Iio (-u))) * (3 : ℝ) ^ α := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) huPos.le]
        ring
      _ ≤ 4 * q * (3 : ℝ) ^ α := by
        apply mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith [(hR₁ u (hr₁.trans huR)).2, hR₂ u (hr₂.trans huR)]
    exact ⟨(min_le_left _ _).trans hLower, hUpper.trans (le_max_left _ _)⟩
  · have hrightSub : Ioi (2 * R) ⊆ tail := by
      intro x hx
      exact (le_of_not_ge hlarge).trans (hx.le.trans (le_abs_self x))
    have hsmallBound : μ.real tail ≤ 1 := by
      have hMono := measureReal_mono (μ := μ) (subset_univ tail)
      simpa [Measure.real] using hMono
    constructor
    · calc
        min (q / 2) (μ.real (Ioi (2 * R))) ≤ μ.real (Ioi (2 * R)) := min_le_right _ _
        _ ≤ μ.real tail := measureReal_mono hrightSub
        _ ≤ μ.real tail * (t + 1) ^ α := le_mul_of_one_le_right htailNonneg hpowOne
    · calc
        μ.real tail * (t + 1) ^ α ≤ (t + 1) ^ α := by
          simpa using mul_le_mul_of_nonneg_right hsmallBound hp.le
        _ ≤ (2 * R + 1) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα.1.le
        _ ≤ max _ _ := le_max_right _ _

private theorem map_odd_eq {μ : Measure ℝ} (hsym : μ.map Neg.neg = μ)
    {f : ℝ → ℝ} (hf : Measurable f) (hodd : ∀ z, f (-z) = -f z) :
    μ.map (fun z => -f z) = μ.map f := by
  calc
    μ.map (fun z => -f z) = μ.map (f ∘ Neg.neg) := by
      congr 1
      exact funext fun z => (hodd z).symm
    _ = (μ.map Neg.neg).map f := (Measure.map_map hf measurable_neg).symm
    _ = μ.map f := by rw [hsym]

private def pairLaw (μ : Measure ℝ) (J : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  μ.map (fun z => (z, J z))

private def entryLawOfOddPerturbation {α : ℝ} (hα : α ∈ Ioo 0 2)
    (J : ℝ → ℝ) (hJ : Measurable J) (hodd : ∀ z, J (-z) = -J z)
    (hmoment : Integrable (fun z => J z ^ 2) (symmetricStable α hα))
    (habs : ∀ z, |z + J z| = |z|) : EntryLaw α := by
  let μ := symmetricStable α hα
  have hstable : IsStableLaw α (stableScale α) μ := symmetricStable_isStable hα
  have hsym := symmetricStable_map_neg hα
  let f : ℝ → ℝ × ℝ := fun z => (z, J z)
  have hf : Measurable f := measurable_id.prodMk hJ
  refine {
    joint := pairLaw μ J
    probability := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hstable.1
    stable := ?_
    symmetricJ := ?_
    secondMoment := ?_
    symmetricSum := ?_
    tails := ?_ }
  · change IsStableLaw α (stableScale α) ((μ.map f).map Prod.fst)
    rw [Measure.map_map measurable_fst hf]
    change IsStableLaw α (stableScale α) (μ.map id)
    rwa [Measure.map_id]
  · change (μ.map f).map (fun x => -x.2) = (μ.map f).map Prod.snd
    have hm : Measurable (fun x : ℝ × ℝ => -x.2) := by fun_prop
    rw [Measure.map_map hm hf, Measure.map_map measurable_snd hf]
    exact map_odd_eq hsym hJ hodd
  · exact (integrable_map_measure
      (measurable_snd.pow_const 2).aestronglyMeasurable hf.aemeasurable).2 hmoment
  · change (μ.map f).map (fun x => -(x.1 + x.2)) = (μ.map f).map (fun x => x.1 + x.2)
    have hm : Measurable (fun x : ℝ × ℝ => -(x.1 + x.2)) := by fun_prop
    have hm' : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := by fun_prop
    rw [Measure.map_map hm hf, Measure.map_map hm' hf]
    apply map_odd_eq hsym (measurable_id.add hJ)
    intro z
    change -z + J (-z) = -(z + J z)
    rw [hodd, neg_add]
  · obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := symmetricStable_tail_bounds hα
    refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
    intro t ht
    have hset : MeasurableSet {x : ℝ × ℝ | |x.1 + x.2| ≥ t} :=
      measurableSet_le measurable_const (by fun_prop)
    change _ ≤ (μ.map f {x | |x.1 + x.2| ≥ t}).toReal ∧
      (μ.map f {x | |x.1 + x.2| ≥ t}).toReal ≤ _
    have hpre : f ⁻¹' {x : ℝ × ℝ | |x.1 + x.2| ≥ t} = {z | |z| ≥ t} := by
      ext z
      change t ≤ |z + J z| ↔ t ≤ |z|
      rw [habs]
    rw [Measure.map_apply hf hset, hpre]
    exact h t ht

/-- For every admissible exponent the entry-law hypotheses hold with `J = 0` almost surely. -/
theorem exists_entryLaw_zero_perturbation {α : ℝ} (hα : α ∈ Ioo 0 2) :
    ∃ law : EntryLaw α, law.joint {x | x.2 ≠ 0} = 0 := by
  refine ⟨entryLawOfOddPerturbation hα (fun _ => 0) measurable_const
    (by simp) (by simp) (by simp), ?_⟩
  change ((symmetricStable α hα).map (fun z => (z, 0))) {x | x.2 ≠ 0} = 0
  have hset : MeasurableSet {x : ℝ × ℝ | x.2 ≠ 0} := by measurability
  have hm : Measurable (fun z : ℝ => (z, (0 : ℝ))) := by fun_prop
  rw [Measure.map_apply hm hset]
  simp

/-- A bounded perturbation can be nonzero with positive probability under the entry-law hypotheses.
It flips the sign of `Z` on a bounded symmetric interval without changing its absolute value. -/
theorem exists_entryLaw_nonzero_perturbation {α : ℝ} (hα : α ∈ Ioo 0 2) :
    ∃ law : EntryLaw α, 0 < law.joint {x | x.2 ≠ 0} := by
  let μ := symmetricStable α hα
  let : IsProbabilityMeasure μ := (symmetricStable_isStable hα).1
  obtain ⟨c₁, _, hc₁, _, htail⟩ := symmetricStable_tail_bounds hα
  have hfar : 0 < μ.real {z | |z| ≥ 1} := lt_of_lt_of_le
    (div_pos hc₁ (Real.rpow_pos_of_pos (by norm_num) _)) (htail 1 one_pos.le).1
  have hnonzero : μ {z | 0 < |z|} ≠ 0 := by
    intro h
    have hnull : μ {z | |z| ≥ 1} = 0 := by
      apply measure_mono_null ?_ h
      intro z hz
      change 1 ≤ |z| at hz
      change 0 < |z|
      exact zero_lt_one.trans_le hz
    simp [Measure.real, hnull] at hfar
  let interval (n : ℕ) : Set ℝ := {z | 0 < |z| ∧ |z| ≤ (n : ℝ)}
  have hunion : (⋃ n, interval n) = {z | 0 < |z|} := by
    ext z
    simp only [interval, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨_, hz, -⟩
      exact hz
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_ge |z|
      exact ⟨n, hz, hn⟩
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null (μ := μ)
    (s := interval) (by rwa [hunion])
  let J (z : ℝ) : ℝ := if |z| ≤ (n : ℝ) then -2 * z else 0
  have hJ : Measurable J := by
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    · exact measurable_const.mul measurable_id
    · exact measurable_const
  have hodd (z : ℝ) : J (-z) = -J z := by
    by_cases hz : |z| ≤ (n : ℝ) <;> simp [J, abs_neg, hz]
  have habs (z : ℝ) : |z + J z| = |z| := by
    by_cases hz : |z| ≤ (n : ℝ)
    · change |z + (if |z| ≤ (n : ℝ) then -2 * z else 0)| = |z|
      rw [ite_eq_left hz, show z + -2 * z = -z by ring, abs_neg]
    · simp [J, hz]
  have hbound (z : ℝ) : |J z| ≤ 2 * (n : ℝ) := by
    by_cases hz : |z| ≤ (n : ℝ)
    · change |if |z| ≤ (n : ℝ) then -2 * z else 0| ≤ 2 * (n : ℝ)
      rw [ite_eq_left hz, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left hz (by norm_num)
    · simp [J, hz, Nat.cast_nonneg]
  have hmoment : Integrable (fun z => J z ^ 2) μ := by
    apply Integrable.mono' (g := fun _ => (2 * (n : ℝ)) ^ 2) (integrable_const _)
      (hJ.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs, abs_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hbound z) 2
  refine ⟨entryLawOfOddPerturbation hα J hJ hodd hmoment habs, ?_⟩
  change 0 < μ.map (fun z => (z, J z)) {x | x.2 ≠ 0}
  have hset : MeasurableSet {x : ℝ × ℝ | x.2 ≠ 0} := by measurability
  have hm : Measurable (fun z : ℝ => (z, J z)) := measurable_id.prodMk hJ
  rw [Measure.map_apply hm hset]
  refine hn.trans_le (measure_mono ?_)
  intro z hz
  change 0 < |z| ∧ |z| ≤ (n : ℝ) at hz
  change J z ≠ 0
  exact by simpa [J, hz.2] using (abs_pos.mp hz.1)

end LevyProbe.StatementChecks
