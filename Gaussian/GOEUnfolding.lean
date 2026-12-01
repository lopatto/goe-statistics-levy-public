module

public import Gaussian.GOEConditioning
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Change the conditional unfolding scale to a fixed density and average over starts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LevyProbe

private theorem exists_scaleBump {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : Continuous F) (hsupp : HasCompactSupport F) :
    ∃ H : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ (∀ a, 0 ≤ H a) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ c : ℝ, |c - 1| < δ → ∀ a, ‖F (c • a) - F a‖ ≤ ε * H a := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin k → ℝ)).mp hsupp.isBounded
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let H : ContDiffBump (0 : Fin k → ℝ) := ⟨2 * R, 3 * R, by positivity, by linarith⟩
  refine ⟨H, H.contDiff, H.hasCompactSupport, H.nonneg', ?_⟩
  intro ε hε
  obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuous_iff.mp (hsupp.uniformContinuous_of_continuous hF) ε hε
  have h2R : 0 < 2 * R := by positivity
  refine ⟨min (1 / 2) (d / (2 * R)), lt_min (by norm_num) (div_pos hd h2R), ?_⟩
  intro c hc a
  have hc0 : 1 / 2 < c := by
    have h := (abs_lt.mp (hc.trans_le (min_le_left _ _))).1
    linarith
  have hcpos : 0 < c := (by norm_num : (0 : ℝ) < 1 / 2).trans hc0
  have hzero (x : Fin k → ℝ) (hx : R < ‖x‖) : F x = 0 := by
    by_contra hne
    have hmem : x ∈ tsupport F := subset_closure hne
    have hnorm : ‖x‖ ≤ R₀ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem
    exact (not_lt_of_ge (hnorm.trans (le_max_left _ _))) hx
  by_cases ha : ‖a‖ ≤ 2 * R
  · have hH : H a = 1 := H.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using ha)
    have hdiff : c • a - a = (c - 1) • a := by rw [sub_smul, one_smul]
    have hdist : dist (c • a) a < d := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans_lt
        ((lt_div_iff₀ h2R).mp (hc.trans_le (min_le_right _ _)))
    simpa only [hH, mul_one, ← dist_eq_norm] using (hmod hdist).le
  · have hca : R < ‖c • a‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      have hmul₁ := mul_lt_mul_of_pos_left (lt_of_not_ge ha) hcpos
      have hmul₂ := mul_lt_mul_of_pos_right hc0 h2R
      linarith [hmul₁, hmul₂]
    rw [hzero a (by linarith [lt_of_not_ge ha]), hzero (c • a) hca, sub_zero, norm_zero]
    exact mul_nonneg hε.le H.nonneg

private theorem eventually_densityRatio {G : ∀ n, Set (UpperEntries n)} {E ρ : ℝ} {s : ℕ → ℝ}
    (hρ : 0 < ρ)
    (hclose : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ G n, |freeDensity x (s n) E - ρ| < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ G n, 0 < freeDensity x (s n) E ∧
      |ρ / freeDensity x (s n) E - 1| < ε := by
  have hρ₂ := half_pos hρ
  filter_upwards [hclose (min (ρ / 2) ((ρ / 2) * ε)) (lt_min hρ₂ (mul_pos hρ₂ hε))] with n hn x hx
  let d := freeDensity x (s n) E
  have hsmall : |d - ρ| < min (ρ / 2) ((ρ / 2) * ε) := hn x hx
  have hlower : ρ / 2 < d := by linarith [(abs_lt.mp (hsmall.trans_le (min_le_left _ _))).1]
  have hd := hρ₂.trans hlower
  refine ⟨hd, ?_⟩
  change |ρ / d - 1| < ε
  rw [show ρ / d - 1 = (ρ - d) / d by field_simp, abs_div, abs_of_pos hd, abs_sub_comm]
  exact (div_lt_iff₀ hd).2 ((hsmall.trans_le (min_le_right _ _)).trans_le
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hlower.le hε.le))

/-- `universalityperturbation3`: deterministic Gaussian-flow convergence along good sequences,
with uniform density convergence and negligible failures, gives fixed-energy universality. -/
theorem tendsto_factorialTest_gaussianMixture_of_good
    (flow : GeneralGaussianFlow) (goeCompact : GOECompactBound)
    (μ : MatrixLaws) [∀ n, IsProbabilityMeasure (μ n)] (G : ∀ n, Set (UpperEntries n))
    (hG : ∀ n, MeasurableSet (G n)) (E ρ δ high A : ℝ) (η₀ r s : ℕ → ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hδ₁ : δ < 1) (hhigh : 0 < high) (hA : 1 < A)
    (hwindow : ∀ᶠ n in atTop, 0 < r n ∧ r n < Real.rpow n (-δ) ∧
      Real.rpow n (δ - 1) < η₀ n ∧ η₀ n < Real.rpow n (-2 * δ) * (r n) ^ 2 ∧
      Real.rpow n δ * η₀ n < s n ∧ s n < Real.rpow n (-δ) * (r n) ^ 2 ∧
      ∀ x ∈ G n, RegularAt x E (r n) (η₀ n) high A)
    (hclose : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ G n, |freeDensity x (s n) E - ρ| < ε)
    (k : ℕ) (hk : 0 < k) (F : (Fin k → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) (hsupp : HasCompactSupport F)
    (hbad : Tendsto (fun n : ℕ => (n : ℝ) ^ k * (μ n).real (G n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => factorialTest (gaussianMixture (μ n) (s n)) E ρ F -
      factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hF.continuous
  obtain ⟨H, hH, hHsupp, hHnonneg, hbump⟩ := exists_scaleBump hF.continuous hsupp
  obtain ⟨MH, hMH⟩ := hHsupp.exists_bound_of_continuous hH.continuous
  let conditional (n : ℕ) (x : UpperEntries n) (d : ℝ) (T : (Fin k → ℝ) → ℝ) :=
    factorialTest (gaussianFrom x (s n)) E d T
  let native (n : ℕ) (x : UpperEntries n) := freeDensity x (s n) E
  let baseline (n : ℕ) (T : (Fin k → ℝ) → ℝ) := factorialTest (goe n) 0 (semicircleDensity 0) T
  have hnonempty : ∀ᶠ n in atTop, (G n).Nonempty := by
    filter_upwards [hbad.eventually (eventually_lt_nhds zero_lt_one), eventually_ge_atTop (1 : ℕ)]
      with n hmass hn
    by_contra h
    have hempty : G n = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hpow : 1 ≤ (n : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hn)
    exact (not_lt_of_ge hpow) (by simpa only [hempty, compl_empty, probReal_univ, mul_one] using hmass)
  have hunif (T : (Fin k → ℝ) → ℝ) (hT : ContDiff ℝ ∞ T) (hTsup : HasCompactSupport T) :
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ G n, ‖conditional n x (native n x) T - baseline n T‖ < ε := by
    apply eventually_uniform_of_goodSequences G _ hnonempty
    intro x hx
    have hw : ∀ᶠ n in atTop, 0 < r n ∧ r n < Real.rpow n (-δ) ∧
        Real.rpow n (δ - 1) < η₀ n ∧ η₀ n < Real.rpow n (-2 * δ) * (r n) ^ 2 ∧
        RegularAt (x n) E (r n) (η₀ n) high A ∧
        Real.rpow n δ * η₀ n < s n ∧ s n < Real.rpow n (-δ) * (r n) ^ 2 := by
      filter_upwards [hwindow, hx] with n hw hxn
      rcases hw with ⟨hr, hr', hη, hη', hs, hs', hreg⟩
      exact ⟨hr, hr', hη, hη', hreg (x n) hxn, hs, hs'⟩
    simpa only [conditional, native, baseline, factorialTest, sub_zero] using
      flow x E δ high A η₀ r s hδ hδ₁ hhigh hA hw k hk T hT hTsup
  obtain ⟨C, hC⟩ := goeCompact k hk H hH hHsupp hHnonneg
  let B := max C 0 + 1
  have hB : 0 < B := by have := le_max_right C 0; dsimp [B]; linarith
  have henv : ∀ᶠ n in atTop, ∀ x ∈ G n, conditional n x (native n x) H ≤ B := by
    filter_upwards [hunif H hH hHsupp 1 one_pos, eventually_ge_atTop k] with n htest hn x hx
    have htest' := (le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using htest x hx)
    have hgoe : baseline n H ≤ C := by simpa only [baseline, factorialTest, sub_zero] using hC n hn
    have hCmax : C ≤ max C 0 := le_max_left _ _
    dsimp [B]
    linarith
  let f (n : ℕ) (x : UpperEntries n) := conditional n x ρ F - baseline n F
  have hgood : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ G n, ‖f n x‖ < ε := by
    intro ε hε
    have hhalf := half_pos hε
    obtain ⟨d, hd, hmod⟩ := hbump ((ε / 2) / B) (div_pos hhalf hB)
    filter_upwards [henv, hunif F hF hsupp (ε / 2) hhalf,
      eventually_densityRatio hρ hclose d hd] with n hb hn hratio x hx
    obtain ⟨hxpos, hxratio⟩ := hratio x hx
    have hchange : ‖conditional n x ρ F - conditional n x (native n x) F‖ ≤ ε / 2 := by
      have hscaled := norm_sub_factorialTest_le (gaussianFrom x (s n)) E ρ (native n x)
        ((ε / 2) / B) hF.continuous.measurable hF.continuous.measurable hH.continuous.measurable hM hM hMH
      have hbound := hscaled fun a => by
        let z : Fin k → ℝ := fun i => (n : ℝ) * native n x * (a i - E)
        have hmul : (ρ / native n x) • z = (fun i => (n : ℝ) * ρ * (a i - E)) := by
          funext i
          change (ρ / native n x) * ((n : ℝ) * native n x * (a i - E)) = _
          have hdens : native n x ≠ 0 := ne_of_gt hxpos
          field_simp [hdens]
        simpa only [hmul] using hmod (ρ / native n x) hxratio z
      exact hbound.trans ((mul_le_mul_of_nonneg_left (hb x hx) (div_nonneg hhalf.le hB.le)).trans_eq
        (div_mul_cancel₀ _ hB.ne'))
    have hsplit : f n x = (conditional n x ρ F - conditional n x (native n x) F) +
        (conditional n x (native n x) F - baseline n F) := by dsimp [f]; ring
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith [hn x hx])
  have hIntegrable (n : ℕ) : Integrable (f n) (μ n) :=
    (integrable_factorialTest_gaussianFrom (μ n) (s n) E ρ hF.continuous.measurable hM).sub
      (integrable_const _)
  have hbound (n : ℕ) (x : UpperEntries n) : ‖f n x‖ ≤ (2 * M) * (n : ℝ) ^ k := by
    have hleft := norm_factorialTest_le (gaussianFrom x (s n)) E ρ hF.continuous.measurable hM
    have hright := norm_factorialTest_le (goe n) 0 (semicircleDensity 0) hF.continuous.measurable hM
    calc
      ‖f n x‖ ≤ ‖conditional n x ρ F‖ + ‖baseline n F‖ := norm_sub_le _ _
      _ ≤ (n : ℝ) ^ k * M + (n : ℝ) ^ k * M := add_le_add hleft hright
      _ = (2 * M) * (n : ℝ) ^ k := by ring
  have htail : Tendsto (fun n : ℕ => (2 * M) * (n : ℝ) ^ k * (μ n).real (G n)ᶜ) atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using (tendsto_const_nhds (x := 2 * M)).mul hbad
  have hlim := tendsto_integral_of_uniform_good μ G hG f hIntegrable hgood _ (fun n x _ => hbound n x) htail
  have hfinal : Tendsto (fun n => factorialTest (gaussianMixture (μ n) (s n)) E ρ F - baseline n F)
      atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards with n
    rw [factorialTest_gaussianMixture (μ n) (s n) E ρ hF.continuous.measurable hM]
    unfold f
    rw [integral_sub (integrable_factorialTest_gaussianFrom (μ n) (s n) E ρ hF.continuous.measurable hM)
      (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
  exact hfinal

/-- `universalityperturbation2`: deterministic unfolding densities may both
vary with size. A ratio tending to one preserves the fixed-energy limit
when the reference scale already gives the compact GOE test comparisons. -/
theorem tendsto_factorialTest_sub_goe_of_tendsto_densityRatio
    (goeCompact : GOECompactBound) (laws : MatrixLaws) [∀ n, IsProbabilityMeasure (laws n)]
    (E : ℝ) (target reference : ℕ → ℝ)
    (hReference : ∀ᶠ n in atTop, 0 < reference n)
    (hRatio : Tendsto (fun n => target n/reference n) atTop (𝓝 1))
    (hNative : ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      Tendsto (fun n => factorialTest (laws n) E (reference n) F-
        factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0))
    {k : ℕ} (hk : 0 < k) {F : (Fin k → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    Tendsto (fun n => factorialTest (laws n) E (target n) F-
      factorialTest (goe n) 0 (semicircleDensity 0) F) atTop (𝓝 0) := by
  obtain ⟨H,hH,hHc,hH₀,hBump⟩ := exists_scaleBump hF.continuous hFc
  obtain ⟨MC,hMC⟩ := goeCompact k hk H hH hHc hH₀
  obtain ⟨MF,hMF⟩ := hFc.exists_bound_of_continuous hF.continuous
  obtain ⟨MH,hMH⟩ := hHc.exists_bound_of_continuous hH.continuous
  let B := max MC 0+1
  have hB : 0 < B := by have h := le_max_right MC 0; dsimp only [B]; linarith only [h]
  have hNativeH := hNative k hk H hH hHc
  have hEnvelope : ∀ᶠ n in atTop, factorialTest (laws n) E (reference n) H ≤ B := by
    filter_upwards [Metric.tendsto_nhds.mp hNativeH 1 one_pos, eventually_ge_atTop k] with n hn hnk
    have hDiff := (le_abs_self _).trans_lt
      (by simpa only [dist_zero_right, Real.norm_eq_abs] using hn)
    have hGOE : factorialTest (goe n) 0 (semicircleDensity 0) H ≤ MC := by
      simpa only [factorialTest, sub_zero] using hMC n hnk
    dsimp only [B]
    linarith only [hDiff, hGOE, le_max_left MC 0]
  have hScale : Tendsto (fun n => factorialTest (laws n) E (target n) F-
      factorialTest (laws n) E (reference n) F) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hδBump⟩ := hBump (ε/(2*B)) (div_pos hε (by positivity))
    filter_upwards [hEnvelope, hReference, Metric.tendsto_nhds.mp hRatio δ hδ] with n hn hd hr
    have hClose : |target n/reference n-1| < δ := by simpa only [Real.dist_eq] using hr
    have hTest := norm_sub_factorialTest_le (laws n) E (target n) (reference n) (ε/(2*B))
      hF.continuous.measurable hF.continuous.measurable hH.continuous.measurable hMF hMF hMH
      (fun x => by
        let z : Fin k → ℝ := fun i => (n : ℝ)*reference n*(x i-E)
        have hScaleArg : (target n/reference n) • z = fun i => (n : ℝ)*target n*(x i-E) := by
          funext i
          change target n/reference n*((n : ℝ)*reference n*(x i-E)) = _
          field_simp [hd.ne']
        simpa only [hScaleArg] using hδBump (target n/reference n) hClose z)
    have hBound : (ε/(2*B))*factorialTest (laws n) E (reference n) H ≤ ε/2 := by
      refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_
      field_simp [hB.ne']
    rw [dist_zero_right]
    exact (hTest.trans hBound).trans_lt (half_lt_self hε)
  have h := hScale.add (hNative k hk F hF hFc)
  simp only [add_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => by ring)

end LevyProbe
