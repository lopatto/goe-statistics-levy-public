module

public import Comparison.InterpolationObservable
import Comparison.InterpolationEvent
import Comparison.LabeledExpectation
import Comparison.ResolventHeight
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Differentiation under the conditional expectation

A positive spectral height puts all projected resolvent coordinates in one
compact box. On any compact subinterval of (-1,1), the interpolation velocity
is bounded by a constant times one plus the sum of the absolute GOE entries.
These bounds justify applying dominated convergence and differentiation.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

private theorem integrable_goe_abs_sum (n : ℕ) :
    Integrable (fun w : UpperEntries n => ∑ k : UpperIndex n, |w k|) (goe n) := by
  classical
  refine integrable_finsetSum _ fun k _ => ?_
  let var (ij : UpperIndex n) : NNReal := ⟨(if ij.1.1 = ij.1.2 then 2 else 1) / (n : ℝ), by positivity⟩
  let μ (ij : UpperIndex n) := gaussianReal 0 (var ij)
  have hprob (ij : UpperIndex n) : IsProbabilityMeasure (μ ij) := by dsimp [μ]; infer_instance
  let _ : ∀ ij, IsProbabilityMeasure (μ ij) := hprob
  have hk : Integrable (id : ℝ → ℝ) (μ k) := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hmap := measurePreserving_eval (μ := μ) k
  exact hmap.integrable_comp_of_integrable hk.norm

/-- `psif`: first absolute noise moments are integrable under each nonzero label law. -/
theorem integrable_conditionalLabelLaw_goe_abs_sum {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (label : UpperIndex n → Bool) (hpos : 0 < jointWithGOE law n (labelClass p label)) :
    Integrable (fun xw => ∑ k : UpperIndex n, |xw.2 k|) (conditionalLabelLaw p law label) := by
  have h := (integrable_goe_abs_sum n).comp_snd (levySequence law n)
  unfold conditionalLabelLaw
  exact (h.restrict).smul_measure (ENNReal.inv_ne_top.mpr hpos.ne')

private theorem continuous_greenCoordinates_parameter {α : ℝ} {n m : ℕ} (p : Cutoffs α)
    (law : EntryLaw α) (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (xw : UpperEntries n × UpperEntries n) (hheight : ∀ a, 0 < height a) :
    Continuous (fun γ => greenCoordinates p law u height proj i j γ xw) := by
  apply continuous_pi
  intro a
  have hG := (continuous_resolventEntry (i a) (j a) (u a) (height a) (hheight a).ne').comp
    (continuous_interpolate_parameter p law xw)
  cases ha : proj a
  · simpa only [greenCoordinates, ha, Bool.false_eq_true, ite_false, Function.comp_def] using Complex.continuous_re.comp hG
  · simpa only [greenCoordinates, ha, ite_true, Function.comp_def] using Complex.continuous_im.comp hG

private theorem norm_greenCoordinates_le {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (xw : UpperEntries n × UpperEntries n) (γ : ℝ) (hheight : ∀ a, 0 < height a) :
    ‖greenCoordinates p law u height proj i j γ xw‖ ≤ ∑ a, (height a)⁻¹ := by
  have hpos (a : Fin m) : 0 ≤ (height a)⁻¹ := (inv_pos.mpr (hheight a)).le
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => hpos a)).2
  intro a
  change ‖if proj a then _ else _‖ ≤ _
  have hG := norm_resolventEntry_le_inv_height (interpolate p law γ xw) (i a) (j a) (u a) (hheight a)
  have hsum : (height a)⁻¹ ≤ ∑ b, (height b)⁻¹ :=
    Finset.single_le_sum (fun b _ => hpos b) (Finset.mem_univ a)
  cases ha : proj a
  · simpa only [ha, Bool.false_eq_true, ite_false, Real.norm_eq_abs] using
      (Complex.abs_re_le_norm _).trans (hG.trans hsum)
  · simpa only [ha, ite_true, Real.norm_eq_abs] using (Complex.abs_im_le_norm _).trans (hG.trans hsum)

/-- A continuous function is bounded uniformly on the image of the projected
resolvent coordinates at fixed positive heights. -/
theorem exists_uniform_greenCoordinate_image_bound {α : ℝ} {n m : ℕ} (p : Cutoffs α)
    (law : EntryLaw α) (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (hheight : ∀ a, 0 < height a) {V : Type*} [NormedAddCommGroup V] {f : (Fin m → ℝ) → V}
    (hf : Continuous f) :
    ∃ C ≥ 0, ∀ γ xw, ‖f (greenCoordinates p law u height proj i j γ xw)‖ ≤ C := by
  let R := ∑ a, (height a)⁻¹
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin m → ℝ) R).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun γ xw => ?_⟩
  refine (hB _ ?_).trans (le_max_left _ _)
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    norm_greenCoordinates_le p law u height proj i j xw γ hheight

/-- `psif`, `gvcompare`: the conditional expectation is continuous also at parameter one. -/
theorem continuous_integral_interpolatedObservable {α : ℝ} {n m : ℕ} (p : Cutoffs α)
    (law : EntryLaw α) (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (hheight : ∀ a, 0 < height a) (μ : Measure (UpperEntries n × UpperEntries n)) [IsFiniteMeasure μ]
    {F : (Fin m → ℝ) → ℝ} (hF : Continuous F) :
    Continuous (fun γ => ∫ xw, F (greenCoordinates p law u height proj i j γ xw) ∂μ) := by
  obtain ⟨B, _, hB⟩ := exists_uniform_greenCoordinate_image_bound p law u height proj i j hheight hF
  refine continuous_iff_continuousAt.2 fun γ => ?_
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun t =>
      (hF.measurable.comp (measurable_greenCoordinates p law u height proj i j t hheight)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all μ (hB t)) (integrable_const B)
    (ae_of_all μ fun xw => (hF.comp (continuous_greenCoordinates_parameter p law u height proj i j xw hheight)).continuousAt)

private theorem measurable_interpolateVelocity {α : ℝ} {n : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (γ : ℝ) : Measurable (interpolateVelocity p law (n := n) γ) := by
  apply measurable_pi_iff.2
  intro k
  have hx : Measurable (fun xw : UpperEntries n × UpperEntries n => xw.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have hr : Measurable (fun xw : UpperEntries n × UpperEntries n => removed p xw.1 k) :=
    (measurable_pi_apply k).comp ((measurable_removed p n).comp measurable_fst)
  have hw : Measurable (fun xw : UpperEntries n × UpperEntries n => xw.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact (hx.sub hr).sub ((hw.const_mul _).div_const _)

private theorem measurable_resolventEntryVariation {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X V : Ω → UpperEntries n} (hX : Measurable X) (hV : Measurable V)
    (i j : Fin n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    Measurable (fun x => resolventEntryVariation (X x) (V x) i j E η) := by
  have hG (a b : Fin n) : Measurable (fun x => resolventEntry (X x) a b E η) :=
    (continuous_resolventEntry a b E η hη.ne').measurable.comp hX
  have hs (a b : Fin n) : Measurable (fun x => ((symmetricFill (V x) a b : ℝ) : ℂ)) := by
    exact Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply _).comp hV)
  unfold resolventEntryVariation
  refine (Finset.measurable_sum _ fun l _ => ?_).neg
  exact (Finset.measurable_sum _ fun k _ => (hG i k).mul (hs k l)).mul (hG l j)

/-- `psif`: the velocity of each projected coordinate is measurable at fixed interpolation time. -/
theorem measurable_greenCoordinateVelocities {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (γ : ℝ) (hheight : ∀ a, 0 < height a) :
    Measurable (greenCoordinateVelocities p law u height proj i j γ) := by
  apply measurable_pi_iff.2
  intro a
  have h := measurable_resolventEntryVariation (measurable_interpolate p law n γ)
    (measurable_interpolateVelocity p law γ) (i a) (j a) (u a) (hheight a)
  cases ha : proj a
  · simpa only [greenCoordinateVelocities, ha, Bool.false_eq_true, ite_false, Function.comp_def] using
      Complex.continuous_re.measurable.comp h
  · simpa only [greenCoordinateVelocities, ha, ite_true, Function.comp_def] using
      Complex.continuous_im.measurable.comp h

/-- `psif`: a deterministic derivative bound at positive spectral height. -/
theorem norm_resolventEntryVariation_le {n : ℕ} (x v : UpperEntries n) (i j : Fin n)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖resolventEntryVariation x v i j E η‖ ≤ (n : ℝ)^2 * η⁻¹ * η⁻¹ * ‖v‖ := by
  let A := fun t : ℝ => x + t • v
  have hA : HasDerivAt A v 0 := by simpa [A] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hA₀ : A 0 = x := by simp [A]
  have hD := hasDerivAt_resolventEntry_path hA i j E hη
  rw [hA₀] at hD
  have hpunctured : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  refine le_of_tendsto hD.tendsto_slope.norm (hpunctured.mono fun t ht₀ => ?_)
  have hmatrix (k : UpperIndex n) : |x k - A t k| ≤ |t| * ‖v‖ := by
    have hEq : x k - A t k = -(t * v k) := by dsimp [A]; ring
    rw [hEq, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (abs_nonneg _)
  have hd := norm_resolventEntry_sub_matrix_le (A t) x i j E hη (by positivity) hmatrix
  rw [slope_def_module, sub_zero, hA₀, norm_smul, Real.norm_eq_abs, abs_inv]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  have ht' : |t| ≠ 0 := abs_ne_zero.mpr ht₀
  field_simp

private theorem norm_greenCoordinateVelocities_le {α : ℝ} {n m : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (xw : UpperEntries n × UpperEntries n) (γ : ℝ) (hheight : ∀ a, 0 < height a) :
    ‖greenCoordinateVelocities p law u height proj i j γ xw‖ ≤
      (∑ a, (n : ℝ)^2 * (height a)⁻¹ * (height a)⁻¹) * ‖interpolateVelocity p law γ xw‖ := by
  let W := interpolateVelocity p law γ xw
  let C (a : Fin m) := (n : ℝ)^2 * (height a)⁻¹ * (height a)⁻¹
  have hC (a : Fin m) : 0 ≤ C a := by
    have hp : 0 ≤ (height a)⁻¹ := (inv_pos.mpr (hheight a)).le
    unfold C
    positivity
  have hS : 0 ≤ (∑ a, C a) * ‖W‖ := mul_nonneg (Finset.sum_nonneg fun a _ => hC a) (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hS).2
  intro a
  have hG := norm_resolventEntryVariation_le (interpolate p law γ xw) W (i a) (j a) (u a) (hheight a)
  have hC' : C a ≤ ∑ b, C b := Finset.single_le_sum (fun b _ => hC b) (Finset.mem_univ a)
  have hBound : ‖resolventEntryVariation (interpolate p law γ xw) W (i a) (j a) (u a) (height a)‖ ≤
      (∑ a, C a) * ‖W‖ := hG.trans (mul_le_mul_of_nonneg_right hC' (norm_nonneg _))
  cases ha : proj a
  · simpa only [greenCoordinateVelocities, ha, Bool.false_eq_true, ite_false, Real.norm_eq_abs] using
      (Complex.abs_re_le_norm _).trans hBound
  · simpa only [greenCoordinateVelocities, ha, ite_true, Real.norm_eq_abs] using
      (Complex.abs_im_le_norm _).trans hBound

private theorem norm_interpolateVelocity_le {α : ℝ} {n : ℕ} (hn : 0 < n) (p : Cutoffs α) (law : EntryLaw α)
    (xw : UpperEntries n × UpperEntries n) {γ r : ℝ} (hγ : |γ| ≤ r) (hr : r < 1) :
    ‖interpolateVelocity p law γ xw‖ ≤ 1 + (Real.sqrt (gaussianTime p law n) / Real.sqrt (1-r^2)) *
      ∑ k : UpperIndex n, |xw.2 k| := by
  let B := Real.sqrt (gaussianTime p law n) / Real.sqrt (1-r^2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS : 0 ≤ 1+B*(∑ k : UpperIndex n, |xw.2 k|) := by positivity
  apply (pi_norm_le_iff_of_nonneg hS).2
  intro k
  rw [Real.norm_eq_abs]
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hν : 0 < p.ν := p.ρ_pos.trans p.ρ_lt_ν
  have hcutoff : Real.rpow n (-p.ν) ≤ 1 := by
    change (n : ℝ) ^ (-p.ν) ≤ 1
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr hν.le))
  have ha : |xw.1 k - removed p xw.1 k| ≤ 1 := by
    unfold removed
    split <;> rename_i hx
    · simp
    · rw [sub_zero]
      exact (lt_of_not_ge hx).le.trans hcutoff
  have hrsq : 0 < 1-r^2 := by
    have hr₀ := (abs_nonneg _).trans hγ
    nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < 1+r by linarith)]
  have hγsq : γ ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs γ]
    exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
  have hR : Real.sqrt (1-r^2) ≤ Real.sqrt (1-γ^2) := Real.sqrt_le_sqrt (by linarith)
  have hγ₁ : |γ| ≤ 1 := hγ.trans hr.le
  have hterm : |γ * Real.sqrt (gaussianTime p law n) * xw.2 k / Real.sqrt (1-γ^2)| ≤
      B*|xw.2 k| := by
    simp only [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt (gaussianTime p law n) * |xw.2 k|) / Real.sqrt (1-γ^2) := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        simpa only [one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hγ₁ (by positivity : 0 ≤ Real.sqrt (gaussianTime p law n) * |xw.2 k|)
      _ ≤ (Real.sqrt (gaussianTime p law n) * |xw.2 k|) / Real.sqrt (1-r^2) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hrsq) hR
      _ = _ := by dsimp [B]; ring
  have hnoise : |xw.2 k| ≤ ∑ l : UpperIndex n, |xw.2 l| :=
    Finset.single_le_sum (f := fun l : UpperIndex n => |xw.2 l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  let a := xw.1 k - removed p xw.1 k
  let d := γ * Real.sqrt (gaussianTime p law n) * xw.2 k / Real.sqrt (1-γ^2)
  have htri : |a-d| ≤ |a|+|d| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 d
  change |a-d| ≤ _
  refine htri.trans ?_
  exact add_le_add ha (hterm.trans (mul_le_mul_of_nonneg_left hnoise hB))

/-- `psif`: differentiate under any finite matrix law with integrable absolute noise. -/
theorem integrable_and_hasDerivAt_integral_interpolatedObservable {α : ℝ} {n m : ℕ} (hn : 0 < n)
    (p : Cutoffs α) (law : EntryLaw α) (u height : Fin m → ℝ) (proj : Fin m → Bool)
    (i j : Fin m → Fin n) (hheight : ∀ a, 0 < height a)
    (μ : Measure (UpperEntries n × UpperEntries n)) [IsFiniteMeasure μ]
    (hW : Integrable (fun xw => ∑ k : UpperIndex n, |xw.2 k|) μ)
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) {γ : ℝ} (hγ : γ ∈ Ioo (-1 : ℝ) 1) :
    Integrable (fun xw => fderiv ℝ F (greenCoordinates p law u height proj i j γ xw)
      (greenCoordinateVelocities p law u height proj i j γ xw)) μ ∧
    HasDerivAt (fun t => ∫ xw, F (greenCoordinates p law u height proj i j t xw) ∂μ)
      (∫ xw, fderiv ℝ F (greenCoordinates p law u height proj i j γ xw)
        (greenCoordinateVelocities p law u height proj i j γ xw) ∂μ) γ := by
  let y (t : ℝ) := greenCoordinates p law u height proj i j t
  let v (t : ℝ) := greenCoordinateVelocities p law u height proj i j t
  let f (t : ℝ) (xw : UpperEntries n × UpperEntries n) := F (y t xw)
  let f' (t : ℝ) (xw : UpperEntries n × UpperEntries n) := fderiv ℝ F (y t xw) (v t xw)
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  obtain ⟨A, _, hA⟩ := exists_uniform_greenCoordinate_image_bound p law u height proj i j hheight hF.continuous
  obtain ⟨C, hC, hCbound⟩ := exists_uniform_greenCoordinate_image_bound p law u height proj i j hheight hD
  have hy (t : ℝ) : Measurable (y t) := measurable_greenCoordinates p law u height proj i j t hheight
  have hv (t : ℝ) : Measurable (v t) := measurable_greenCoordinateVelocities p law u height proj i j t hheight
  have hf (t : ℝ) : Measurable (f t) := hF.continuous.measurable.comp (hy t)
  have hf' (t : ℝ) : Measurable (f' t) := ContinuousLinearMap.measurable_apply₂.comp
    ((hD.measurable.comp (hy t)).prodMk (hv t))
  have hf₀ : Integrable (f γ) μ :=
    (integrable_const A).mono' (hf γ).aestronglyMeasurable (ae_of_all μ (hA γ))
  let r := (1+|γ|)/2
  have hγ₁ : |γ| < 1 := abs_lt.mpr (by simpa only [mem_Ioo] using hγ)
  have hr : r < 1 := by dsimp [r]; linarith
  have hγr : |γ| < r := by dsimp [r]; linarith
  have hnhds : Ioo (-r) r ∈ 𝓝 γ := Ioo_mem_nhds (abs_lt.mp hγr).1 (abs_lt.mp hγr).2
  let B := Real.sqrt (gaussianTime p law n) / Real.sqrt (1-r^2)
  let K (a : Fin m) := (n : ℝ)^2 * (height a)⁻¹ * (height a)⁻¹
  have hK (a : Fin m) : 0 ≤ K a := by
    have hp : 0 ≤ (height a)⁻¹ := (inv_pos.mpr (hheight a)).le
    unfold K
    positivity
  let D := ∑ a, K a
  have hD₀ : 0 ≤ D := Finset.sum_nonneg fun a _ => hK a
  let bound (xw : UpperEntries n × UpperEntries n) := C*D*(1+B*∑ k : UpperIndex n, |xw.2 k|)
  have hInt : Integrable bound μ := ((integrable_const 1).add (hW.const_mul B)).const_mul (C*D)
  have hBound (xw : UpperEntries n × UpperEntries n) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      ‖f' t xw‖ ≤ bound xw := by
    have ht' : |t| ≤ r := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hv' : ‖v t xw‖ ≤ D * ‖interpolateVelocity p law t xw‖ :=
      norm_greenCoordinateVelocities_le p law u height proj i j xw t hheight
    have hvel := norm_interpolateVelocity_le hn p law xw ht' hr
    change ‖fderiv ℝ F (y t xw) (v t xw)‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ F (y t xw)‖ * ‖v t xw‖ := (fderiv ℝ F (y t xw)).le_opNorm _
      _ ≤ C*(D*‖interpolateVelocity p law t xw‖) :=
        mul_le_mul (hCbound t xw) hv' (norm_nonneg _) hC
      _ ≤ _ := by
        unfold bound
        rw [mul_assoc C D]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvel hD₀) hC
  have hDiff (xw : UpperEntries n × UpperEntries n) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      HasDerivAt (fun s => f s xw) (f' t xw) t := by
    have ht₁ : t ∈ Ioo (-1 : ℝ) 1 := ⟨(by linarith [ht.1]), ht.2.trans hr⟩
    exact hasDerivAt_interpolatedObservable p law u height proj i j xw ht₁ hheight F
      ((hF.differentiable (by simp)) _)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) hf₀ (hf' γ).aestronglyMeasurable
    (ae_of_all μ hBound) hInt (ae_of_all μ hDiff)

/-- `psif`, `Proofm1`: the derivative of the conditioned comparison observable
is its expected samplewise derivative, expressed using coordinate partials. -/
theorem hasDerivAt_conditionalGreenObservable {α : ℝ} {n m : ℕ} (hn : 0 < n) (p : Cutoffs α)
    (law : EntryLaw α) (label : UpperIndex n → Bool) (hpos : 0 < jointWithGOE law n (labelClass p label))
    (u height : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (hheight : ∀ a, 0 < height a) {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    {γ : ℝ} (hγ : γ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => ∫ xw, F (greenCoordinates p law u height proj i j t xw) ∂(conditionalLabelLaw p law label))
      (∫ xw, ∑ a, coordinateDerivative F (fun _ : Fin 1 => a)
        (greenCoordinates p law u height proj i j γ xw) *
        greenCoordinateVelocities p law u height proj i j γ xw a ∂(conditionalLabelLaw p law label)) γ := by
  let μ := conditionalLabelLaw p law label
  let _ : IsProbabilityMeasure μ := conditionalLabelLaw_probability p law label hpos
  have hW : Integrable (fun xw => ∑ k : UpperIndex n, |xw.2 k|) μ :=
    integrable_conditionalLabelLaw_goe_abs_sum p law label hpos
  simpa only [fderiv_apply_eq_sum_coordinateDerivative] using
    (integrable_and_hasDerivAt_integral_interpolatedObservable hn p law u height proj i j hheight μ hW hF hγ).2

end LevyProbe
