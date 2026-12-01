module

public import Comparison.ScaledSiteDerivative
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Comparison.ResolventHeight

/-! Summation and integration of the exact one-site derivative. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LevyProbe

/-- All projected site coordinates are jointly continuous in the base array
and the real increment. -/
theorem continuous_projectedSiteCoordinates_uncurry {n m : ℕ} (k : UpperIndex n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (hη : ∀ a, 0 < η a) :
    Continuous (fun xr : UpperEntries n × ℝ => projectedSiteCoordinates xr.1 k E η proj i j xr.2) := by
  apply continuous_pi
  intro a
  have hfill : Continuous (fun xr : UpperEntries n × ℝ => addAtSite xr.1 k xr.2) := by
    apply continuous_pi
    intro l
    by_cases hl : l = k
    · simp only [addAtSite, hl, ite_true]
      fun_prop
    · simp only [addAtSite, hl, ite_false, add_zero]
      fun_prop
  have hcoord := (continuous_resolventEntry (i a) (j a) (E a) (η a) (hη a).ne').comp hfill
  cases ha : proj a
  · simpa only [projectedSiteCoordinates, ha, Bool.false_eq_true, ite_false, Function.comp_def]
      using Complex.continuous_re.comp hcoord
  · simpa only [projectedSiteCoordinates, ha, ite_true, Function.comp_def]
      using Complex.continuous_im.comp hcoord

private theorem measurable_deriv_siteTest_at_parameter {n m : ℕ} (k : UpperIndex n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (hη : ∀ a, 0 < η a)
    {F : (Fin m → ℝ) → ℝ} (hF : Continuous F) :
    Measurable (fun xr : UpperEntries n × ℝ => deriv (F ∘ projectedSiteCoordinates xr.1 k E η proj i j) xr.2) := by
  exact measurable_deriv_with_param (𝕜 := ℝ)
    (f := fun x : UpperEntries n => F ∘ projectedSiteCoordinates x k E η proj i j)
    (hF.comp (continuous_projectedSiteCoordinates_uncurry k E η proj i j hη))

private theorem integrable_normalizedSiteVelocity {α : ℝ} {n : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (label : UpperIndex n → Bool) (hp : 0 < jointWithGOE law n (labelClass p label))
    (γ : ℝ) (k : UpperIndex n) : Integrable (fun xw => siteNormalizedVelocity p law γ xw k)
      (conditionalLabelLaw p law label) := by
  let μ := conditionalLabelLaw p law label
  have _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hp.ne'
  let s := (n : ℝ)^(-p.ν)
  let A (xw : UpperEntries n × UpperEntries n) := smallPart s (xw.1 k)
  let W (xw : UpperEntries n × UpperEntries n) := xw.2 k
  have hm : Measurable (smallPart s) :=
    Measurable.ite (measurableSet_belowCutoff s) measurable_id measurable_const
  have hA : Integrable A μ := by
    refine (integrable_const s).mono' (hm.comp ((measurable_pi_apply k).comp measurable_fst)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun xw => ?_)
    change |smallPart s (xw.1 k)| ≤ s
    by_cases h : |xw.1 k| < s
    · simpa [smallPart, h] using h.le
    · simpa [smallPart, h] using Real.rpow_nonneg (Nat.cast_nonneg n) (-p.ν)
  have hmW : Measurable W := (measurable_pi_apply k).comp measurable_snd
  have hW : Integrable W μ := by
    have hGauss : Integrable (id : ℝ → ℝ) (gaussianReal 0 (goeCoordinateVariance k)) :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
    rw [← map_eval_conditionalLabelLaw_goe p law label k hp] at hGauss
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hmW.aemeasurable).1 hGauss
  have hSub := (hA.const_mul (Real.sqrt (1-γ^2))).sub
    (hW.const_mul (γ * Real.sqrt (gaussianTime p law n)))
  convert hSub using 1
  funext xw
  simp only [siteNormalizedVelocity, ← smallPart_eq_sub_removed, A, W, mul_assoc, Pi.sub_apply, s]

private theorem exists_uniform_siteTestDerivative_bound {α : ℝ} {n m : ℕ}
    (p : Cutoffs α) (law : EntryLaw α)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (hη : ∀ a, 0 < η a)
    (γ : ℝ) (k : UpperIndex n) {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    ∃ C : ℝ, ∀ xw : UpperEntries n × UpperEntries n,
      ‖deriv (F ∘ projectedSiteCoordinates (interpolate p law γ xw) k E η proj i j) 0‖ ≤ C := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_uniform_greenCoordinate_image_bound p law E η proj i j hη hF.continuous
  obtain ⟨C₁, hC₁, h₁⟩ := exists_uniform_greenCoordinate_image_bound p law E η proj i j hη
    (hF.continuous_fderiv one_ne_zero)
  let B : ℝ := max 1 (∑ a, (η a)⁻¹)
  have hB : 1 ≤ B := le_max_left _ _
  have hbound (xw : UpperEntries n × UpperEntries n) : ‖deriv (F ∘ projectedSiteCoordinates (interpolate p law γ xw) k E η proj i j) 0‖ ≤
      max C₀ C₁ * (2*B^2) := by
    have hGbound (a : Fin m) (u v : Fin n) :
        ‖resolventEntry (addAtSite (interpolate p law γ xw) k 0) u v (E a) (η a)‖ ≤ B := by
      exact (norm_resolventEntry_le_inv_height _ u v (E a) (hη a)).trans
        ((Finset.single_le_sum (fun b _ => (inv_pos.mpr (hη b)).le) (Finset.mem_univ a)).trans (le_max_right _ _))
    have hcoord : projectedSiteCoordinates (interpolate p law γ xw) k E η proj i j 0 =
        greenCoordinates p law E η proj i j γ xw := by
      funext a
      have hx : addAtSite (interpolate p law γ xw) k 0 = interpolate p law γ xw := by
        funext l; simp [addAtSite]
      simp only [projectedSiteCoordinates, hx, greenCoordinates]
    have htest (d : ℕ) (hd : d ≤ 1) : ‖iteratedFDeriv ℝ d F
        (projectedSiteCoordinates (interpolate p law γ xw) k E η proj i j 0)‖ ≤ max C₀ C₁ := by
      have hcases : d = 0 ∨ d = 1 := by omega
      rcases hcases with rfl | rfl
      · rw [hcoord, norm_iteratedFDeriv_zero]
        exact (h₀ γ xw).trans (le_max_left _ _)
      · rw [hcoord, norm_iteratedFDeriv_one]
        exact (h₁ γ xw).trans (le_max_right _ _)
    simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, mul_assoc] using
      norm_iteratedDeriv_siteTest_le (interpolate p law γ xw) k E η proj i j
      (fun a => (hη a).ne') 1 0 hB hGbound hF htest
  exact ⟨_, hbound⟩

/-- Each site term in the conditional analytic derivative is integrable. -/
theorem integrable_weighted_siteTestDerivative {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (label : UpperIndex n → Bool) (hp : 0 < jointWithGOE law n (labelClass p label))
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n) (hη : ∀ a, 0 < η a)
    (γ : ℝ) (k : UpperIndex n) {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    Integrable (fun xw => siteNormalizedVelocity p law γ xw k *
      deriv (F ∘ projectedSiteCoordinates (removedSiteStart p law γ xw k) k E η proj i j)
        (siteGamma p law γ xw k)) (conditionalLabelLaw p law label) := by
  let G' (xr : UpperEntries n × ℝ) := deriv (F ∘ projectedSiteCoordinates xr.1 k E η proj i j) xr.2
  let φ (xw : UpperEntries n × UpperEntries n) := (interpolate p law γ xw, (0 : ℝ))
  let G := G' ∘ φ
  have htuple : Measurable φ := (measurable_interpolate p law n γ).prodMk measurable_const
  have hG' : Measurable G' := measurable_deriv_siteTest_at_parameter k E η proj i j hη (F := F) hF.continuous
  have hG : Measurable G := hG'.comp htuple
  obtain ⟨C, hC⟩ := exists_uniform_siteTestDerivative_bound p law E η proj i j hη γ k hF
  have hbound (xw : UpperEntries n × UpperEntries n) : ‖G xw‖ ≤ C := hC xw
  have hterm : Integrable (fun xw : UpperEntries n × UpperEntries n =>
      siteNormalizedVelocity p law γ xw k * G xw) (conditionalLabelLaw p law label) :=
    (integrable_normalizedSiteVelocity p law label hp γ k).mul_bdd (c := C)
      hG.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  refine hterm.congr (Filter.Eventually.of_forall fun xw => ?_)
  exact congrArg (fun y => siteNormalizedVelocity p law γ xw k * y)
    (deriv_siteTest_interpolate_eq_removed p law E η proj i j xw γ k (fun a => (hη a).ne') hF)

/-- The integrated derivative splits into the finite sum of actual site expectations. -/
theorem scaled_deriv_conditionalGreenObservable_eq_sum_integral_sites {α : ℝ} {n m : ℕ}
    (hn : 0 < n) (p : Cutoffs α) (law : EntryLaw α) (label : UpperIndex n → Bool)
    (hpos : 0 < jointWithGOE law n (labelClass p label)) (E η : Fin m → ℝ)
    (proj : Fin m → Bool) (i j : Fin m → Fin n) {γ : ℝ} (hγ : γ ∈ Ioo (-1 : ℝ) 1)
    (hη : ∀ a, 0 < η a) {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) :
    Real.sqrt (1-γ^2) * deriv (fun t => ∫ xw,
      F (greenCoordinates p law E η proj i j t xw) ∂(conditionalLabelLaw p law label)) γ =
      ∑ k, ∫ xw, siteNormalizedVelocity p law γ xw k *
        deriv (F ∘ projectedSiteCoordinates (removedSiteStart p law γ xw k) k E η proj i j)
          (siteGamma p law γ xw k) ∂(conditionalLabelLaw p law label) := by
  rw [scaled_deriv_conditionalGreenObservable_eq_integral_sum_sites hn p law label hpos E η proj i j hγ hη hF,
    integral_finsetSum _ (fun k _ => integrable_weighted_siteTestDerivative p law label hpos E η proj i j hη γ k hF)]

end LevyProbe
