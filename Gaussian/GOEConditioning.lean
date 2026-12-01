module

public import Reduction.Transfer
public import Reduction.SpectrumMeasurability
import Mathlib.MeasureTheory.Integral.Prod

/-! Conditioning a Gaussian-flow factorial test on its independent start. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LevyProbe

/-- `vmatrix`: add the prescribed GOE noise to the first matrix. -/
def addGaussian {n : ℕ} (s : ℝ) (xw : UpperEntries n × UpperEntries n) : UpperEntries n :=
  fun i => xw.1 i + Real.sqrt s * xw.2 i

private theorem measurable_addGaussian {n : ℕ} (s : ℝ) :
    Measurable (addGaussian (n := n) s) := by
  unfold addGaussian
  fun_prop

/-- `vmatrix`: mix independent GOE noise with a random initial matrix. -/
def gaussianMixture {n : ℕ} (μ : Measure (UpperEntries n)) (s : ℝ) : Measure (UpperEntries n) :=
  (μ.prod (goe n)).map (addGaussian s)

instance gaussianMixture_probability {n : ℕ} (μ : Measure (UpperEntries n)) [IsProbabilityMeasure μ]
    (s : ℝ) : IsProbabilityMeasure (gaussianMixture μ s) := by
  unfold gaussianMixture
  infer_instance

instance gaussianFrom_probability {n : ℕ} (x : UpperEntries n) (s : ℝ) :
    IsProbabilityMeasure (gaussianFrom x s) := by
  unfold gaussianFrom
  infer_instance

/-- `vmatrix`: the noisy removal law is the Gaussian mixture of the removed law. -/
theorem perturbedLaw_eq_gaussianMixture {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) :
    perturbedLaw p law n = gaussianMixture (removedLaw p law n) (gaussianTime p law n) := by
  unfold perturbedLaw gaussianMixture jointWithGOE removedLaw
  rw [← Measure.map_id (μ := goe n),
    Measure.map_prod_map _ _ (measurable_removed p n) measurable_id,
    Measure.map_map (measurable_addGaussian _) ((measurable_removed p n).prodMap measurable_id),
    Measure.map_id]
  congr 1
  funext xw i
  simp [interpolate, addGaussian]

/-- `correlation`: the ordered-distinct test sum for a fixed matrix. -/
def factorialSum {n k : ℕ} (E ρ : ℝ) (F : (Fin k → ℝ) → ℝ) (x : UpperEntries n) : ℝ := by
  classical
  exact ∑ ι : Fin k ↪ Fin n, F (fun i => (n : ℝ) * ρ * (eigenvalue x (ι i) - E))

private theorem measurable_factorialSum {n k : ℕ} (E ρ : ℝ)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) :
    Measurable (factorialSum (n := n) E ρ F) := by
  classical
  unfold factorialSum
  apply Finset.measurable_sum _
  intro ι _
  exact hF.comp (Measurable.of_eval fun i => ((measurable_eigenvalue (ι i)).sub_const E).const_mul _)

/-- `universalityperturbation3`: the pointwise factorial sum has at most `n ^ k` terms. -/
theorem norm_factorialSum_le {n k : ℕ} (E ρ : ℝ) {F : (Fin k → ℝ) → ℝ}
    {M : ℝ} (hF : ∀ a, ‖F a‖ ≤ M) (x : UpperEntries n) :
    ‖factorialSum E ρ F x‖ ≤ (n : ℝ) ^ k * M := by
  classical
  have hM := (norm_nonneg (F 0)).trans (hF 0)
  have hnum : Fintype.card (Fin k ↪ Fin n) ≤ n ^ k := by
    simpa using Fintype.card_le_of_injective (fun ι : Fin k ↪ Fin n => (ι : Fin k → Fin n))
      Function.Embedding.coe_injective
  unfold factorialSum
  calc
    ‖∑ ι : Fin k ↪ Fin n, F (fun i => (n : ℝ) * ρ * (eigenvalue x (ι i) - E))‖ ≤
        ∑ ι : Fin k ↪ Fin n, ‖F (fun i => (n : ℝ) * ρ * (eigenvalue x (ι i) - E))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin k ↪ Fin n, M := Finset.sum_le_sum (fun _ _ => hF _)
    _ = (Fintype.card (Fin k ↪ Fin n) : ℝ) * M := by simp
    _ ≤ (n : ℝ) ^ k * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) hM

/-- `correlation`: integration against the factorial measure equals the expected factorial sum. -/
theorem factorialTest_eq_integral_factorialSum {n k : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] (E ρ : ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    factorialTest μ E ρ F = ∫ x, factorialSum E ρ F x ∂μ := by
  unfold factorialTest factorialSum
  have hu : Measurable (fun a : Fin k → ℝ => fun i => (n : ℝ) * ρ * (a i - E)) := by fun_prop
  exact integral_correlation μ _ (hF.comp hu) (fun a => hM _)

/-- `universalityperturbation3`: a probability law preserves the factorial test norm bound. -/
theorem norm_factorialTest_le {n k : ℕ} (μ : Measure (UpperEntries n))
    [IsProbabilityMeasure μ] (E ρ : ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) : ‖factorialTest μ E ρ F‖ ≤ (n : ℝ) ^ k * M := by
  rw [factorialTest_eq_integral_factorialSum μ E ρ hF hM]
  simpa [Measure.real] using norm_integral_le_of_norm_le_const
    (μ := μ) (Eventually.of_forall (norm_factorialSum_le E ρ hM))

private theorem integrable_noisyFactorialSum {n k : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] (s E ρ : ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    Integrable (fun xw => factorialSum E ρ F (addGaussian s xw)) (μ.prod (goe n)) :=
  (integrable_const ((n : ℝ) ^ k * M)).mono'
    ((measurable_factorialSum E ρ hF).comp (measurable_addGaussian s)).aestronglyMeasurable
    (Eventually.of_forall fun xw => norm_factorialSum_le E ρ hM (addGaussian s xw))

private theorem factorialTest_gaussianFrom_eq_noiseIntegral {n k : ℕ} (x : UpperEntries n)
    (s E ρ : ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    factorialTest (gaussianFrom x s) E ρ F = ∫ w, factorialSum E ρ F (addGaussian s (x, w)) ∂goe n := by
  rw [factorialTest_eq_integral_factorialSum _ E ρ hF hM, gaussianFrom]
  exact integral_map (((measurable_addGaussian s).comp measurable_prodMk_left).aemeasurable)
    (measurable_factorialSum E ρ hF).aestronglyMeasurable

/-- `universalityperturbation3`: conditional expectations at a fixed unfolding scale are integrable. -/
theorem integrable_factorialTest_gaussianFrom {n k : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] (s E ρ : ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    Integrable (fun x => factorialTest (gaussianFrom x s) E ρ F) μ := by
  simp_rw [factorialTest_gaussianFrom_eq_noiseIntegral _ s E ρ hF hM]
  exact (integrable_noisyFactorialSum μ s E ρ hF hM).integral_prod_left

/-- `universalityperturbation3`: Fubini gives the factorial test of the random-start mixture. -/
theorem factorialTest_gaussianMixture {n k : ℕ} (μ : Measure (UpperEntries n))
    [IsProbabilityMeasure μ] (s E ρ : ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) :
    factorialTest (gaussianMixture μ s) E ρ F = ∫ x, factorialTest (gaussianFrom x s) E ρ F ∂μ := by
  rw [factorialTest_eq_integral_factorialSum _ E ρ hF hM, gaussianMixture,
    integral_map (measurable_addGaussian s).aemeasurable
      (measurable_factorialSum E ρ hF).aestronglyMeasurable,
    integral_prod _ (integrable_noisyFactorialSum μ s E ρ hF hM)]
  simp_rw [factorialTest_gaussianFrom_eq_noiseIntegral _ s E ρ hF hM]

/-- `universalityperturbation3`: convergence along all deterministic good sequences is uniform
over good starts, provided a good start is available at every sufficiently large size. -/
theorem eventually_uniform_of_goodSequences {X : ℕ → Type*} [∀ n, Inhabited (X n)]
    (G : ∀ n, Set (X n)) (f : ∀ n, X n → ℝ)
    (hG : ∀ᶠ n in atTop, (G n).Nonempty)
    (hseq : ∀ x : ∀ n, X n, (∀ᶠ n in atTop, x n ∈ G n) →
      Tendsto (fun n => f n (x n)) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ G n, ‖f n x‖ < ε := by
  classical
  intro ε hε
  let bad (n : ℕ) := ∃ x ∈ G n, ε ≤ ‖f n x‖
  let x (n : ℕ) : X n :=
    if h : bad n then Classical.choose h
    else if hg : (G n).Nonempty then Classical.choose hg else default
  have hx : ∀ᶠ n in atTop, x n ∈ G n := hG.mono fun n hg => by
    by_cases hb : bad n
    · simpa [x, hb] using (Classical.choose_spec hb).1
    · simpa [x, hb, hg] using Classical.choose_spec hg
  have htest := (Metric.tendsto_nhds.mp (hseq x hx) ε hε)
  filter_upwards [htest] with n hn y hy
  by_contra! h
  have hb : bad n := ⟨y, hy, h⟩
  exact (not_lt_of_ge (Classical.choose_spec hb).2) (by simpa [x, hb, dist_zero_right] using hn)

/-- `correlation`: bounded measurable factorial sums are integrable for finite matrix laws. -/
theorem integrable_factorialSum {n k : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] (E ρ : ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ a, ‖F a‖ ≤ M) : Integrable (factorialSum E ρ F) μ :=
  (integrable_const ((n : ℝ) ^ k * M)).mono' (measurable_factorialSum E ρ hF).aestronglyMeasurable
    (Eventually.of_forall (norm_factorialSum_le E ρ hM))

/-- `universalityperturbation3`: an envelope on tuple tests bounds the change of factorial scale. -/
theorem norm_sub_factorialTest_le {n k : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] (E ρ ρ' b : ℝ) {F G H : (Fin k → ℝ) → ℝ}
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    {MF MG MH : ℝ} (hMF : ∀ a, ‖F a‖ ≤ MF) (hMG : ∀ a, ‖G a‖ ≤ MG) (hMH : ∀ a, ‖H a‖ ≤ MH)
    (hcompare : ∀ a : Fin k → ℝ,
      ‖F (fun i => (n : ℝ) * ρ * (a i - E)) - G (fun i => (n : ℝ) * ρ' * (a i - E))‖ ≤
        b * H (fun i => (n : ℝ) * ρ' * (a i - E))) :
    ‖factorialTest μ E ρ F - factorialTest μ E ρ' G‖ ≤ b * factorialTest μ E ρ' H := by
  classical
  rw [factorialTest_eq_integral_factorialSum μ E ρ hF hMF,
    factorialTest_eq_integral_factorialSum μ E ρ' hG hMG,
    factorialTest_eq_integral_factorialSum μ E ρ' hH hMH,
    ← integral_sub (integrable_factorialSum μ E ρ hF hMF)
      (integrable_factorialSum μ E ρ' hG hMG), ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_factorialSum μ E ρ' hH hMH).const_mul b)
  filter_upwards with x
  unfold factorialSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ι _ => hcompare (fun i => eigenvalue x (ι i))))

/-- `universalityperturbation3`: average a uniformly small good-event error, while a
polynomial factorial bound controls its integral on the exceptional event. -/
theorem tendsto_integral_of_uniform_good {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)] (G : ∀ n, Set (X n))
    (hG : ∀ n, MeasurableSet (G n)) (f : ∀ n, X n → ℝ) (hf : ∀ n, Integrable (f n) (μ n))
    (hgood : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ G n, ‖f n x‖ < ε)
    (bound : ℕ → ℝ) (hbound : ∀ n x, x ∉ G n → ‖f n x‖ ≤ bound n)
    (hbad : Tendsto (fun n => bound n * (μ n).real (G n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂μ n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₂ := half_pos hε
  filter_upwards [hgood (ε / 2) hε₂, (Metric.tendsto_nhds.mp hbad (ε / 2) hε₂)] with n hsmall htail
  have hmass : (μ n).real (G n) ≤ 1 := by
    rw [← probReal_univ (μ := μ n)]
    exact measureReal_mono (subset_univ _)
  have hin : ‖∫ x in G n, f n x ∂μ n‖ ≤ ε / 2 := by
    refine (norm_integral_le_of_norm_le_const (C := ε / 2) ?_).trans ?_
    · filter_upwards [ae_restrict_mem (μ := μ n) (hG n)] with x hx
      exact (hsmall x hx).le
    · rw [measureReal_restrict_apply_univ]
      exact mul_le_of_le_one_right hε₂.le hmass
  have hout : ‖∫ x in (G n)ᶜ, f n x ∂μ n‖ ≤ bound n * (μ n).real (G n)ᶜ := by
    rw [← measureReal_restrict_apply_univ]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [ae_restrict_mem (μ := μ n) (hG n).compl] with x hx
    exact hbound n x hx
  rw [dist_zero_right, ← integral_add_compl (hG n) (hf n)]
  refine (norm_add_le _ _).trans_lt ?_
  rw [dist_zero_right, Real.norm_eq_abs] at htail
  have htail' := (le_abs_self _).trans_lt htail
  linarith

end LevyProbe
