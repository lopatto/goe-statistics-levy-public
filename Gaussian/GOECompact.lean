module

public import Gaussian.GOECount
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Extend compact GOE factorial bounds from even sizes to all sizes by taking a principal minor. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

namespace LevyProbe

/-- `universalityperturbation3`: the compact GOE factorial bound restricted to even sizes. -/
def EvenGOECompactBound : Prop :=
  ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    (∀ x, 0 ≤ F x) → ∃ C : ℝ, ∀ n ≥ k, Even n →
      factorialTest (goe n) 0 (semicircleDensity 0) F ≤ C

private theorem pow_count_le_descFactorial (d k : ℕ) :
    (d : ℝ) ^ k ≤ (2 * (k : ℝ)) ^ k + (2 : ℝ) ^ k * (d.descFactorial k : ℝ) := by
  by_cases h : 2 * k ≤ d
  · have hnat : d ≤ 2 * (d + 1 - k) := by omega
    have hreal : (d : ℝ) ≤ 2 * ((d + 1 - k : ℕ) : ℝ) := by exact_mod_cast hnat
    have hfac : ((d + 1 - k : ℕ) : ℝ) ^ k ≤ (d.descFactorial k : ℝ) := by
      exact_mod_cast Nat.pow_sub_le_descFactorial d k
    calc
      (d : ℝ) ^ k ≤ (2 * ((d + 1 - k : ℕ) : ℝ)) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hreal _
      _ = (2 : ℝ) ^ k * (((d + 1 - k : ℕ) : ℝ) ^ k) := mul_pow ..
      _ ≤ (2 : ℝ) ^ k * (d.descFactorial k : ℝ) := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ ≤ (2 * (k : ℝ)) ^ k + (2 : ℝ) ^ k * (d.descFactorial k : ℝ) := by
        linarith [show 0 ≤ (2 * (k : ℝ)) ^ k by positivity]
  · have hle : (d : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hle k).trans
      (le_add_of_nonneg_right (by positivity))

private theorem pow_add_one_le (d : ℕ) (k : ℕ) :
    ((d : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * (1 + (d : ℝ) ^ k) := by
  have hmax : (d : ℝ) + 1 ≤ 2 * max 1 (d : ℝ) := by
    linarith [le_max_left (1 : ℝ) (d : ℝ), le_max_right (1 : ℝ) (d : ℝ)]
  calc
    ((d : ℝ) + 1) ^ k ≤ (2 * max 1 (d : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hmax _
    _ = (2 : ℝ) ^ k * (max 1 (d : ℝ)) ^ k := mul_pow ..
    _ ≤ (2 : ℝ) ^ k * (1 + (d : ℝ) ^ k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total (1 : ℝ) (d : ℝ) with h | h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h, one_pow]
        exact le_add_of_nonneg_right (by positivity)

private theorem measurable_unfoldedCount_pow {n : ℕ} (R : ℝ) (k : ℕ) :
    Measurable (fun x : UpperEntries n => (unfoldedEigenvalueCount x R : ℝ) ^ k) := by
  have hcast : Measurable (fun t : ℕ => (t : ℝ)) := Measurable.of_discrete
  exact (hcast.comp (measurable_unfoldedEigenvalueCount R)).pow_const k

private theorem integrable_unfoldedCount_pow {n : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] (R : ℝ) (k : ℕ) :
    Integrable (fun x => (unfoldedEigenvalueCount x R : ℝ) ^ k) μ := by
  apply (integrable_const ((n : ℝ) ^ k)).mono' (measurable_unfoldedCount_pow R k).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast unfoldedEigenvalueCount_le x R) _

/-- `universalityperturbation3`: even-size compact factorial bounds control all even-size
moments of a compact unfolded count. -/
theorem even_unfoldedCount_moment_bound (h : EvenGOECompactBound) {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) :
    ∃ C ≥ 0, ∀ n ≥ k, Even n → (∫ x, (unfoldedEigenvalueCount x R : ℝ) ^ k ∂goe n) ≤ C := by
  let H : ContDiffBump (0 : Fin k → ℝ) := ⟨R, 2 * R, hR, by linarith⟩
  have hH₁ (a : Fin k → ℝ) (ha : ‖a‖ ≤ R) : H a = 1 := H.one_of_mem_closedBall (by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha)
  have hHnorm (a : Fin k → ℝ) : ‖H a‖ ≤ 1 := by
    rw [Real.norm_of_nonneg H.nonneg]
    exact H.le_one
  obtain ⟨C, hC⟩ := h k hk H H.contDiff H.hasCompactSupport H.nonneg'
  refine ⟨(2 * (k : ℝ)) ^ k + (2 : ℝ) ^ k * max C 0, by positivity, ?_⟩
  intro n hn hen
  have hn₀ := hk.trans_le hn
  have hF := integrable_factorialSum (goe n) 0 (semicircleDensity 0) H.continuous.measurable hHnorm
  have hpoint (x : UpperEntries n) : (unfoldedEigenvalueCount x R : ℝ) ^ k ≤
      (2 * (k : ℝ)) ^ k + (2 : ℝ) ^ k * factorialSum 0 (semicircleDensity 0) H x :=
    (pow_count_le_descFactorial _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (descFactorial_unfoldedEigenvalueCount_le_factorialSum hn₀ hR.le H.nonneg' hH₁ x) (by positivity)))
  calc
    _ ≤ ∫ x, ((2 * (k : ℝ)) ^ k + (2 : ℝ) ^ k * factorialSum 0 (semicircleDensity 0) H x) ∂goe n :=
      integral_mono (integrable_unfoldedCount_pow (goe n) R k) ((integrable_const _).add (hF.const_mul _)) hpoint
    _ = (2 * (k : ℝ)) ^ k + (2 : ℝ) ^ k * factorialTest (goe n) 0 (semicircleDensity 0) H := by
      rw [integral_add (integrable_const _) (hF.const_mul _), integral_const_mul,
        factorialTest_eq_integral_factorialSum (goe n) 0 (semicircleDensity 0) H.continuous.measurable hHnorm]
      simp only [integral_const, probReal_univ, one_smul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hC n hn hen).trans (le_max_left _ _)) (by positivity))

/-- `universalityperturbation3`: every unfolded count moment is bounded using only even GOE sizes. -/
theorem unfoldedCount_moment_bound_of_even (h : EvenGOECompactBound) {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) : ∃ C ≥ 0, ∀ n ≥ k,
      (∫ x, (unfoldedEigenvalueCount x R : ℝ) ^ k ∂goe n) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := even_unfoldedCount_moment_bound h (show 0 < 2 * R by positivity) hk
  refine ⟨(2 : ℝ) ^ k * (1 + C), by positivity, ?_⟩
  intro n hn
  have hn₀ := hk.trans_le hn
  by_cases hen : Even n
  · refine (integral_mono (integrable_unfoldedCount_pow (goe n) R k)
      (integrable_unfoldedCount_pow (goe n) (2 * R) k) (fun x => ?_)).trans
      ((hbound n hn hen).trans ?_)
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
        exact_mod_cast unfoldedEigenvalueCount_mono x (show R ≤ 2 * R by linarith)) _
    · exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  · have heven : Even (n + 1) := by simpa only [Nat.even_add_one, Nat.not_even_iff_odd] using hen
    let f : Fin n ↪o Fin (n + 1) := Fin.castSuccOrderEmb
    let g : UpperEntries (n + 1) → UpperEntries n :=
      fun x => Real.sqrt (((n + 1 : ℕ) : ℝ) / n) • principalUpperEntries f x
    have hg : Measurable g := by
      dsimp [g]
      fun_prop
    have hmap : (goe (n + 1)).map g = goe n := goe_map_rescaledPrincipal hn₀ f
    have hm := integrable_unfoldedCount_pow (goe (n + 1)) (2 * R) k
    have hpoint (x : UpperEntries (n + 1)) : (unfoldedEigenvalueCount (g x) R : ℝ) ^ k ≤
        (2 : ℝ) ^ k * (1 + (unfoldedEigenvalueCount x (2 * R) : ℝ) ^ k) := by
      have hcnt := unfoldedEigenvalueCount_rescaledPrincipal_le hn₀ hR.le f x
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcnt) k).trans (pow_add_one_le _ _)
    calc
      _ = ∫ x, (unfoldedEigenvalueCount (g x) R : ℝ) ^ k ∂goe (n + 1) := by
        rw [← hmap]
        exact integral_map hg.aemeasurable (measurable_unfoldedCount_pow R k).aestronglyMeasurable
      _ ≤ ∫ x, (2 : ℝ) ^ k * (1 + (unfoldedEigenvalueCount x (2 * R) : ℝ) ^ k) ∂goe (n + 1) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
          (((integrable_const (1 : ℝ)).add hm).const_mul _) (Eventually.of_forall hpoint)
      _ = (2 : ℝ) ^ k * (1 + ∫ x, (unfoldedEigenvalueCount x (2 * R) : ℝ) ^ k ∂goe (n + 1)) := by
        rw [integral_const_mul, integral_add (integrable_const _) hm]
        simp only [integral_const, probReal_univ, one_smul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (hbound (n + 1) (by omega) heven)) (by positivity)

/-- `universalityperturbation3`: uniform unfolded count moments control the compact factorial tests. -/
theorem goeCompactBound_of_unfoldedCount_moments
    (h : ∀ {R : ℝ}, 0 < R → ∀ {k : ℕ}, 0 < k → ∃ C ≥ 0, ∀ n ≥ k,
      (∫ x, (unfoldedEigenvalueCount x R : ℝ) ^ k ∂goe n) ≤ C) : GOECompactBound := by
  intro k hk F hF hsupp hnonneg
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin k → ℝ)).mp hsupp.isBounded
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hF.continuous
  have hM₀ : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0)
  obtain ⟨C, _, hC⟩ := h hR hk
  refine ⟨M * C, ?_⟩
  intro n hn
  have hn₀ := hk.trans_le hn
  have hzero (x : Fin k → ℝ) (hx : R < ‖x‖) : F x = 0 := by
    by_contra hne
    have hmem : x ∈ tsupport F := subset_closure hne
    have hnorm : ‖x‖ ≤ R₀ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem
    exact (not_lt_of_ge (hnorm.trans (le_max_left _ _))) hx
  have hpoint (x : UpperEntries n) : factorialSum 0 (semicircleDensity 0) F x ≤
      M * (unfoldedEigenvalueCount x R : ℝ) ^ k := by
    rw [mul_comm M]
    have hx := norm_factorialSum_le_unfoldedEigenvalueCount hn₀ hR.le hM₀ hM hzero x
    rw [Real.norm_eq_abs] at hx
    exact (le_abs_self _).trans hx
  change (∫ a, F (fun i => (n : ℝ) * semicircleDensity 0 * a i) ∂correlation (goe n) k) ≤ _
  have hfact : factorialTest (goe n) 0 (semicircleDensity 0) F ≤ M * C := by
    rw [factorialTest_eq_integral_factorialSum (goe n) 0 (semicircleDensity 0) hF.continuous.measurable hM]
    have hm := integrable_unfoldedCount_pow (goe n) R k
    calc
      _ ≤ ∫ x, M * (unfoldedEigenvalueCount x R : ℝ) ^ k ∂goe n :=
        integral_mono (integrable_factorialSum (goe n) 0 (semicircleDensity 0) hF.continuous.measurable hM)
          (hm.const_mul M) hpoint
      _ = M * (∫ x, (unfoldedEigenvalueCount x R : ℝ) ^ k ∂goe n) := by rw [integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC n hn) hM₀
  simpa only [factorialTest, sub_zero] using hfact

/-- `universalityperturbation3`: the even-size GOE compact factorial bound entails the full bound. -/
theorem goeCompactBound_of_even (h : EvenGOECompactBound) : GOECompactBound := by
  apply goeCompactBound_of_unfoldedCount_moments
  intro R hR k hk
  exact unfoldedCount_moment_bound_of_even h hR hk

end LevyProbe
