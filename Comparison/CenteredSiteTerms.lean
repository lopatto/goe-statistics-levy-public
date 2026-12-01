module

public import Comparison.ConditionalFactorization
public import Comparison.SiteReplacement
import Comparison.GaussianMoments
import EntryLaw.CategoryLaws

/-! The centered terms in the labeled single-site expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LevyProbe

/-- The normalized interpolation velocity at a selected upper entry. -/
def siteNormalizedVelocity {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (γ : ℝ) (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n) : ℝ :=
  Real.sqrt (1 - γ ^ 2) * (xw.1 k - removed p xw.1 k) -
    γ * (Real.sqrt (gaussianTime p law n) * xw.2 k)

section FixedSite

variable {α : ℝ} {n : ℕ} (p : Cutoffs α) (law : EntryLaw α)
  (label : UpperIndex n → Bool) (γ : ℝ) (k : UpperIndex n)

local notation "Ω" => UpperEntries n × UpperEntries n
local notation "M" => conditionalLabelLaw p law label
local notation "s" => (n : ℝ) ^ (-p.ν)
local notation "R" => (n : ℝ) ^ (-p.ρ)
local notation "d" => Real.sqrt (1 - γ ^ 2)
local notation "σ" => Real.sqrt (gaussianTime p law n)
local notation "A" => (fun xw : Ω => smallPart s (Prod.fst xw k))
local notation "Y" => (fun xw : Ω => σ * Prod.snd xw k)

/-- The interpolation start with the selected site fixed to zero. -/
def zeroSiteStart (xw : Ω) : UpperEntries n :=
  Function.update (interpolate p law γ xw) k 0

private theorem measurable_update_site {z : Ω → UpperEntries n} {v : Ω → ℝ}
    (hz : Measurable z) (hv : Measurable v) :
    Measurable (fun xw => Function.update (z xw) k (v xw)) := by
  apply measurable_pi_iff.2
  intro i
  by_cases hi : i = k
  · subst i
    simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne hi, Function.comp_def] using (measurable_pi_apply i).comp hz

/-- The scalar small-entry gate is measurable. -/
theorem measurable_small_part : Measurable (smallPart s) :=
  Measurable.ite (measurableSet_belowCutoff s) measurable_id measurable_const

private theorem measurable_site_small : Measurable A :=
  (measurable_small_part (n := n) p).comp ((measurable_pi_apply k).comp measurable_fst)

/-- The start with the selected site fixed to zero is measurable. -/
theorem measurable_zero_site_start : Measurable (zeroSiteStart p law γ k) :=
  measurable_update_site k (measurable_interpolate p law n γ) measurable_const

/-- The removed site replacement is measurable in both original arrays. -/
theorem measurable_removed_site_start : Measurable (fun xw => removedSiteStart p law γ xw k) :=
  measurable_update_site k (measurable_interpolate p law n γ)
    ((measurable_pi_apply k).comp ((measurable_removed p n).comp measurable_fst))

/-- The large-entry site replacement is measurable in both original arrays. -/
theorem measurable_large_site_start : Measurable (fun xw => largeSiteStart p law γ xw k) := by
  let v := fun xw : Ω => xw.1 k
  have hv : Measurable v := (measurable_pi_apply k).comp measurable_fst
  exact measurable_update_site k (measurable_interpolate p law n γ)
    (Measurable.ite (measurableSet_le measurable_const (show Measurable (fun xw => |v xw|) by fun_prop)) hv measurable_const)

/-- The zero start ignores the selected heavy-tailed coordinate. -/
theorem zero_start_update_first (x w : UpperEntries n) (t : ℝ) :
    zeroSiteStart p law γ k (Function.update x k t,w) = zeroSiteStart p law γ k (x,w) := by
  funext i
  by_cases hi : i = k
  · subst i; simp [zeroSiteStart]
  · simp [zeroSiteStart, interpolate, removed, Function.update_of_ne hi]

/-- The zero start ignores the selected Gaussian coordinate. -/
theorem zero_start_update_second (x w : UpperEntries n) (t : ℝ) :
    zeroSiteStart p law γ k (x,Function.update w k t) = zeroSiteStart p law γ k (x,w) := by
  funext i
  by_cases hi : i = k
  · subst i; simp [zeroSiteStart]
  · simp [zeroSiteStart, interpolate, Function.update_of_ne hi]

/-- The removed start ignores Gaussian resampling at the selected site. -/
theorem removed_start_update_second (x w : UpperEntries n) (t : ℝ) :
    removedSiteStart p law γ (x,Function.update w k t) k = removedSiteStart p law γ (x,w) k := by
  funext i
  by_cases hi : i = k
  · subst i; simp [removedSiteStart]
  · simp [removedSiteStart, interpolate, Function.update_of_ne hi]

/-- The large-only start ignores Gaussian resampling at the selected site. -/
theorem large_start_update_second (x w : UpperEntries n) (t : ℝ) :
    largeSiteStart p law γ (x,Function.update w k t) k = largeSiteStart p law γ (x,w) k := by
  funext i
  by_cases hi : i = k
  · subst i; simp [largeSiteStart]
  · simp [largeSiteStart, interpolate, Function.update_of_ne hi]

private theorem removed_start_eq_zero_start_of_small_ne_zero (xw : Ω) (h : A xw ≠ 0) :
    removedSiteStart p law γ xw k = zeroSiteStart p law γ k xw := by
  have hx : |xw.1 k| < s := by
    by_contra hs
    apply h
    simp [smallPart, hs]
  simp [removedSiteStart, zeroSiteStart, removed, Real.rpow_eq_pow, not_le_of_gt hx]

private theorem integral_small_marginal_pow_zero {a : ℕ} (ha : Odd a) :
    (∫ t, (smallPart s t) ^ a ∂(cond (scaledEntryLaw law n) (labelEntrySet R (label k)))) = 0 := by
  apply integral_eq_zero_of_map_neg
    (cond_map_neg_eq_of_symmetric (scaledEntryLaw_map_neg law n)
      (measurableSet_labelEntrySet R (label k)) (by ext t; cases label k <;> simp [labelEntrySet, abs_neg]))
    ((measurable_small_part (n := n) p).pow_const a)
  intro t
  have h : smallPart s (-t) = -smallPart s t := by simp [smallPart, abs_neg]; split <;> simp_all
  rw [h, ha.neg_pow]

private theorem integral_goe_scalar_pow_zero {b : ℕ} (hb : Odd b) :
    (∫ t, (σ * t) ^ b ∂(gaussianReal 0 (goeCoordinateVariance k))) = 0 := by
  have hsym : (gaussianReal 0 (goeCoordinateVariance k)).map Neg.neg =
      gaussianReal 0 (goeCoordinateVariance k) := by
    rw [gaussianReal_map_neg, neg_zero]
  apply integral_eq_zero_of_map_neg hsym (by fun_prop)
  intro t
  rw [mul_neg, hb.neg_pow]

/-- Odd Gaussian powers vanish against a coefficient that ignores that Gaussian coordinate. -/
theorem integral_conditionalLabelLaw_mul_gaussian_power_zero
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : Ω → ℝ} (hB : Measurable B)
    (hBinv : ∀ x w t, B (x, Function.update w k t) = B (x,w)) {b : ℕ} (hb : Odd b) :
    (∫ xw, B xw * (Y xw) ^ b ∂M) = 0 := by
  rw [integral_conditionalLabelLaw_mul_goe_coordinate p law label hp k hB
    (show Measurable (fun t : ℝ => (σ * t) ^ b) from by fun_prop) hBinv,
    integral_goe_scalar_pow_zero p law k hb, mul_zero]

private theorem measurable_site_noise : Measurable Y :=
  measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)

private theorem norm_site_small_le (xw : Ω) : ‖A xw‖ ≤ s := by
  change |smallPart s (xw.1 k)| ≤ s
  by_cases h : |xw.1 k| < s
  · simpa [smallPart, h] using h.le
  · simpa [smallPart, h] using Real.rpow_nonneg (Nat.cast_nonneg n) (-p.ν)

private theorem integrable_noise_power
    (hp : 0 < jointWithGOE law n (labelClass p label)) (b : ℕ) :
    Integrable (fun xw : Ω => (Y xw) ^ b) M := by
  have hs : Integrable (fun t : ℝ => t ^ b) (gaussianReal 0 (goeCoordinateVariance k)) := by
    have hLp : MemLp (id : ℝ → ℝ) (b : ℝ≥0∞) (gaussianReal 0 (goeCoordinateVariance k)) :=
      memLp_id_gaussianReal' _ (by simp)
    exact hLp.integrable_norm_pow'.mono' (by fun_prop)
      (Filter.Eventually.of_forall fun t => by simp [norm_pow])
  have hs' : Integrable (fun t : ℝ => (σ * t) ^ b) (gaussianReal 0 (goeCoordinateVariance k)) := by
    simpa only [mul_pow] using hs.const_mul (σ ^ b)
  rw [← map_eval_conditionalLabelLaw_goe p law label k hp] at hs'
  exact (integrable_map_measure ((show Measurable (fun t : ℝ => (σ * t)^b) by fun_prop).aestronglyMeasurable)
    (((measurable_pi_apply k).comp measurable_snd).aemeasurable)).mp hs'

private theorem integrable_weighted_monomial
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : Ω → ℝ}
    (hB : Measurable B) {C : ℝ} (hC : ∀ xw, ‖B xw‖ ≤ C) (a b : ℕ) :
    Integrable (fun xw : Ω => B xw * (A xw) ^ a * (Y xw) ^ b) M := by
  refine (integrable_noise_power p law label k hp b).bdd_mul (c := C * s ^ a)
    (hB.mul ((measurable_site_small p k).pow_const a)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun xw => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul (hC xw) (pow_le_pow_left₀ (norm_nonneg _) (norm_site_small_le p k xw) a)
    (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hC xw))

/-- Every monomial with an odd small or Gaussian power cancels at the removed start. -/
theorem integral_conditionalLabelLaw_mul_removed_monomial_zero
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    (hB : Measurable B) {a b : ℕ} (hodd : Odd a ∨ Odd b) :
    (∫ xw, B (removedSiteStart p law γ xw k) * (A xw) ^ a * (Y xw) ^ b ∂M) = 0 := by
  rcases hodd with ha | hb
  · have ha₀ : a ≠ 0 := by rcases ha with ⟨j, hj⟩; omega
    let Q (xw : Ω) := B (zeroSiteStart p law γ k xw) * (Y xw)^b
    have hQ : Measurable Q := (hB.comp (measurable_zero_site_start p law γ k)).mul
      ((measurable_site_noise p law k).pow_const b)
    calc
      _ = ∫ xw, Q xw * (A xw) ^ a ∂M := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun xw => by
          dsimp only [Q]
          by_cases h : smallPart s (xw.1 k) = 0
          · simp only [h, zero_pow ha₀, mul_zero, zero_mul]
          · rw [removed_start_eq_zero_start_of_small_ne_zero p law γ k xw h]
            ring
      _ = _ := by
        have h := integral_conditionalLabelLaw_mul_entry_coordinate p law label hp k hQ
          ((measurable_small_part (n := n) p).pow_const a) (fun x w t => by
            dsimp only [Q]
            rw [zero_start_update_first])
        rw [integral_small_marginal_pow_zero p law label k ha, mul_zero] at h
        exact h
  · exact integral_conditionalLabelLaw_mul_gaussian_power_zero p law label k hp
      ((hB.comp (measurable_removed_site_start p law γ k)).mul ((measurable_site_small p k).pow_const a))
      (fun x w t => congrArg (fun u => B u * (smallPart s (x k))^a)
        (removed_start_update_second p law γ k x w t)) hb

/-- `l:vanish`: the degree-one contribution at the removed start cancels exactly. -/
theorem integral_conditionalLabelLaw_removed_normalizedVelocity_zero
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    (hB : Measurable B) {C : ℝ} (hC : ∀ u, ‖B u‖ ≤ C) :
    (∫ xw, B (removedSiteStart p law γ xw k) * siteNormalizedVelocity p law γ xw k ∂M) = 0 := by
  let F (xw : Ω) := B (removedSiteStart p law γ xw k)
  have hF : Measurable F := hB.comp (measurable_removed_site_start p law γ k)
  have hInt := integrable_weighted_monomial p law label k hp hF (fun xw => hC _)
  have hA : Integrable (fun xw => F xw * A xw) M := by simpa using hInt 1 0
  have hY : Integrable (fun xw => F xw * Y xw) M := by simpa using hInt 0 1
  change (∫ xw, F xw * siteNormalizedVelocity p law γ xw k ∂M) = _
  simp_rw [siteNormalizedVelocity, ← smallPart_eq_sub_removed, mul_sub, mul_left_comm (F _) d,
    mul_left_comm (F _) γ]
  rw [integral_sub (hA.const_mul d) (hY.const_mul γ), integral_const_mul, integral_const_mul]
  have h1 := integral_conditionalLabelLaw_mul_removed_monomial_zero p law label γ k hp hB
    (a := 1) (b := 0) (Or.inl (by decide))
  have h2 := integral_conditionalLabelLaw_mul_removed_monomial_zero p law label γ k hp hB
    (a := 0) (b := 1) (Or.inr (by decide))
  simpa only [pow_one, pow_zero, mul_one, F, h1, h2, mul_zero, sub_self] using
    (show d * (∫ xw, F xw * (A xw)^1 * (Y xw)^0 ∂M) -
      γ * (∫ xw, F xw * (A xw)^0 * (Y xw)^1 ∂M) = 0 by rw [h1, h2, mul_zero, mul_zero, sub_self])

/-- `l:vanish`: the degree-three contribution at the removed start cancels exactly. -/
theorem integral_conditionalLabelLaw_removed_gamma_sq_mul_normalizedVelocity_zero
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    (hB : Measurable B) {C : ℝ} (hC : ∀ u, ‖B u‖ ≤ C) :
    (∫ xw, B (removedSiteStart p law γ xw k) *
      siteGamma p law γ xw k ^ 2 * siteNormalizedVelocity p law γ xw k ∂M) = 0 := by
  let F (xw : Ω) := B (removedSiteStart p law γ xw k)
  let monomial (a b : ℕ) (xw : Ω) := F xw * (A xw)^a * (Y xw)^b
  let c₃ := γ^2 * d
  let c₂ := 2*γ*d^2-γ^3
  let c₁ := d^3-2*γ^2*d
  let c₀ := -γ*d^2
  have hF : Measurable F := hB.comp (measurable_removed_site_start p law γ k)
  have hpol (xw : Ω) : F xw * siteGamma p law γ xw k ^ 2 * siteNormalizedVelocity p law γ xw k =
      c₃ * monomial 3 0 xw + c₂ * monomial 2 1 xw + c₁ * monomial 1 2 xw + c₀ * monomial 0 3 xw := by
    simp only [c₃, c₂, c₁, c₀, monomial, siteGamma, siteNormalizedVelocity, smallPart_eq_sub_removed]
    ring
  have hInt (a b : ℕ) : Integrable (monomial a b) M :=
    integrable_weighted_monomial p law label k hp hF (fun xw => hC _) a b
  have h₃ := (hInt 3 0).const_mul c₃
  have h₂ := (hInt 2 1).const_mul c₂
  have h₁ := (hInt 1 2).const_mul c₁
  have h₀ := (hInt 0 3).const_mul c₀
  have hzero (a b : ℕ) (ho : Odd a ∨ Odd b) : (∫ xw, monomial a b xw ∂M) = 0 :=
    integral_conditionalLabelLaw_mul_removed_monomial_zero p law label γ k hp hB ho
  change (∫ xw, F xw * siteGamma p law γ xw k ^ 2 * siteNormalizedVelocity p law γ xw k ∂M) = 0
  simp_rw [hpol]
  have hsum₃ := integral_add ((h₃.add h₂).add h₁) h₀
  have hsum₂ := integral_add (h₃.add h₂) h₁
  have hsum₁ := integral_add h₃ h₂
  simp only [Pi.add_apply] at hsum₃ hsum₂ hsum₁
  rw [hsum₃, hsum₂, hsum₁]
  simp only [integral_const_mul, hzero 3 0 (Or.inl (by decide)), hzero 2 1 (Or.inr (by decide)),
    hzero 1 2 (Or.inl (by decide)), hzero 0 3 (Or.inr (by decide)), mul_zero, add_zero]

/-- The conditional label places each coordinate in its exact category. -/
theorem ae_coordinate_mem_label : ∀ᵐ xw : Ω ∂M, xw.1 k ∈ labelEntrySet R (label k) := by
  have hset : MeasurableSet (labelClass p label) := by
    rw [labelClass_eq_rectangle]
    exact (MeasurableSet.univ_pi (fun i => measurableSet_labelEntrySet R (label i))).prod MeasurableSet.univ
  have hmem : ∀ᵐ xw : Ω ∂M, xw ∈ labelClass p label :=
    ae_cond_mem hset
  filter_upwards [hmem] with xw hxw
  rw [labelClass_eq_rectangle] at hxw
  exact (Set.mem_univ_pi.mp hxw.1) k

private theorem ae_small_zero_of_large_label (hn : 0 < n) (hlabel : label k = true) :
    ∀ᵐ xw : Ω ∂M, A xw = 0 := by
  filter_upwards [ae_coordinate_mem_label p law label k] with xw hx
  have hc : s ≤ R :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (neg_le_neg p.ρ_lt_ν.le)
  have hx' : R ≤ |xw.1 k| := by simpa [labelEntrySet, hlabel] using hx
  simp [smallPart, not_lt_of_ge (hc.trans hx')]

/-- At a label-zero site the large-entry start fixes the site to zero. -/
theorem ae_large_start_eq_zero_of_small_label (hlabel : label k = false) :
    ∀ᵐ xw : Ω ∂M, largeSiteStart p law γ xw k = zeroSiteStart p law γ k xw := by
  filter_upwards [ae_coordinate_mem_label p law label k] with xw hx
  have hx' : |xw.1 k| < R := by simpa [labelEntrySet, hlabel] using hx
  simp [largeSiteStart, zeroSiteStart, largeEntryAt, Real.rpow_eq_pow, not_le_of_gt hx']

private theorem integral_conditionalLabelLaw_large_mul_gate_function (hp : 0 < jointWithGOE law n (labelClass p label))
    {B : UpperEntries n → ℝ} {gate f : ℝ → ℝ} (hB : Measurable B) (hg : Measurable gate) (hf : Measurable f)
    (hz : ∀ t : ℝ, R ≤ |t| → gate t = 0) :
    (∫ xw, B (largeSiteStart p law γ xw k) * f (gate (xw.1 k)) ∂M) =
      (∫ xw, B (largeSiteStart p law γ xw k) ∂M) * (∫ xw, f (gate (xw.1 k)) ∂M) := by
  cases hlabel : label k
  · have hZ := ae_large_start_eq_zero_of_small_label p law label γ k hlabel
    calc
      _ = ∫ xw, B (zeroSiteStart p law γ k xw) * f (gate (xw.1 k)) ∂M := by
        apply integral_congr_ae
        filter_upwards [hZ] with xw hx
        rw [hx]
      _ = _ := by
        have hf' := hf.comp hg
        have hprod := integral_conditionalLabelLaw_mul_entry_coordinate p law label hp k
          (hB.comp (measurable_zero_site_start p law γ k)) hf'
          (fun x w t => congrArg B (zero_start_update_first p law γ k x w t))
        rw [← integral_conditionalLabelLaw_eval p law label k hp hf'] at hprod
        have hmean : (∫ xw, B (zeroSiteStart p law γ k xw) ∂M) =
            ∫ xw, B (largeSiteStart p law γ xw k) ∂M := by
          exact integral_congr_ae (hZ.mono fun xw hx => congrArg B hx.symm)
        simpa only [Function.comp_apply, hmean] using hprod
  · have hA : ∀ᵐ xw : Ω ∂M, gate (xw.1 k) = 0 := by
      filter_upwards [ae_coordinate_mem_label p law label k] with xw hx
      exact hz _ (by simpa [labelEntrySet, hlabel] using hx)
    have hfC : (fun xw : Ω => f (gate (xw.1 k))) =ᵐ[M] fun _ => f 0 :=
      hA.mono fun _ hx => congrArg f hx
    have : IsProbabilityMeasure M := cond_isProbabilityMeasure hp.ne'
    rw [integral_congr_ae hfC, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    calc
      _ = ∫ xw, B (largeSiteStart p law γ xw k) * f 0 ∂M := by
        exact integral_congr_ae (hfC.mono fun xw hx => congrArg (fun b => B (largeSiteStart p law γ xw k) * b) hx)
      _ = _ := integral_mul_const _ _

/-- The small amplitude factors from the large-start coefficient under every positive label. -/
theorem integral_conditionalLabelLaw_large_mul_small_function (hn : 0 < n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    {f : ℝ → ℝ} (hB : Measurable B) (hf : Measurable f) :
    (∫ xw, B (largeSiteStart p law γ xw k) * f (A xw) ∂M) =
      (∫ xw, B (largeSiteStart p law γ xw k) ∂M) * (∫ xw, f (A xw) ∂M) := by
  have hc : s ≤ R :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (neg_le_neg p.ρ_lt_ν.le)
  exact integral_conditionalLabelLaw_large_mul_gate_function p law label γ k hp hB
    (measurable_small_part p) hf (fun t ht => by simp [smallPart, not_lt_of_ge (hc.trans ht)])

/-- The pair of small and Gaussian amplitudes jointly factors from the large
start, with exact marginal expectations even in the large-label case. -/
theorem integral_conditionalLabelLaw_large_mul_small_noise (hn : 0 < n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    {f g : ℝ → ℝ} (hB : Measurable B) (hf : Measurable f) (hg : Measurable g) :
    (∫ xw, B (largeSiteStart p law γ xw k) * f (A xw) * g (Y xw) ∂M) =
      (∫ xw, B (largeSiteStart p law γ xw k) ∂M) *
      (∫ xw, f (A xw) ∂M) * (∫ xw, g (Y xw) ∂M) := by
  let F (xw : Ω) := B (largeSiteStart p law γ xw k) * f (A xw)
  have hF : Measurable F := (hB.comp (measurable_large_site_start p law γ k)).mul
    (hf.comp (measurable_site_small p k))
  have hgin : Measurable (fun t : ℝ => g (σ * t)) := hg.comp (by fun_prop)
  have h := integral_conditionalLabelLaw_mul_goe_coordinate p law label hp k hF hgin
    (fun x w t => congrArg (fun u => B u * f (smallPart s (x k)))
      (large_start_update_second p law γ k x w t))
  have hgmean : (∫ xw, g (Y xw) ∂M) = ∫ t, g (σ*t) ∂(gaussianReal 0 (goeCoordinateVariance k)) := by
    rw [← map_eval_conditionalLabelLaw_goe p law label k hp]
    exact (integral_map (μ := M) (f := fun t : ℝ => g (σ * t))
      (((measurable_pi_apply k).comp measurable_snd).aemeasurable) hgin.aestronglyMeasurable).symm
  rw [← hgmean] at h
  have hfmean := integral_conditionalLabelLaw_large_mul_small_function p law label γ k hn hp hB hf
  change (∫ xw, F xw * g (Y xw) ∂M) = _
  rw [h, hfmean]

/-- `ugammauestimate2`: the second-degree coefficient at the large start
factors, with the exact heavy-tailed versus Gaussian variance difference. -/
theorem integral_conditionalLabelLaw_large_gamma_mul_normalizedVelocity (hn : 0 < n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    (hB : Measurable B) {C : ℝ} (hC : ∀ u, ‖B u‖ ≤ C) :
    (∫ xw, B (largeSiteStart p law γ xw k) * siteGamma p law γ xw k *
      siteNormalizedVelocity p law γ xw k ∂M) =
      (γ*d) * ((if label k then 0 else gaussianTime p law n / n) -
        gaussianTime p law n * (goeCoordinateVariance k : ℝ)) *
        (∫ xw, B (largeSiteStart p law γ xw k) ∂M) := by
  let F (xw : Ω) := B (largeSiteStart p law γ xw k)
  let T (a b : ℕ) (xw : Ω) := F xw * (A xw)^a * (Y xw)^b
  let r := γ*d
  let q := d^2-γ^2
  have hF : Measurable F := hB.comp (measurable_large_site_start p law γ k)
  have hPol : (fun xw => F xw * siteGamma p law γ xw k * siteNormalizedVelocity p law γ xw k) =
      fun xw => r * (T 2 0 xw - T 0 2 xw) + q * T 1 1 xw := by
    funext xw
    simp only [r, q, T, siteGamma, siteNormalizedVelocity, smallPart_eq_sub_removed]
    ring
  have hInt (a b : ℕ) : Integrable (T a b) M :=
    integrable_weighted_monomial p law label k hp hF (fun xw => hC _) a b
  have hFactA : (∫ xw, T 2 0 xw ∂M) = (∫ xw, F xw ∂M)*(∫ xw, (A xw)^2 ∂M) := by
    simpa only [T, F, pow_zero, mul_one] using
      integral_conditionalLabelLaw_large_mul_small_function p law label γ k hn hp hB
        (show Measurable (fun t : ℝ => t^2) by fun_prop)
  have _ : IsProbabilityMeasure M := cond_isProbabilityMeasure hp.ne'
  have hFactY : (∫ xw, T 0 2 xw ∂M) = (∫ xw, F xw ∂M)*(∫ xw, (Y xw)^2 ∂M) := by
    simpa [T, F] using
      integral_conditionalLabelLaw_large_mul_small_noise p law label γ k hn hp hB
        (measurable_const (a := (1 : ℝ))) (show Measurable (fun t : ℝ => t^2) by fun_prop)
  have hFactAY : (∫ xw, T 1 1 xw ∂M) = 0 := by
    simpa only [T, pow_one, Pi.mul_apply] using integral_conditionalLabelLaw_mul_gaussian_power_zero p law label k hp
      (hF.mul (measurable_site_small p k))
      (fun x w t => congrArg (fun u => B u * smallPart s (x k))
        (large_start_update_second p law γ k x w t)) (b := 1) (by decide)
  have hvar : (∫ xw, (A xw)^2 ∂M) - (∫ xw, (Y xw)^2 ∂M) =
      (if label k then 0 else gaussianTime p law n / n) -
        gaussianTime p law n * (goeCoordinateVariance k : ℝ) := by
    have hA : Integrable (fun xw : Ω => (A xw)^2) M := by
      simpa using integrable_weighted_monomial p law label k hp
        (measurable_const (a := (1 : ℝ))) (C := 1) (fun _ => by simp) 2 0
    have hY := integrable_noise_power p law label k hp 2
    rw [← integral_sub hA hY]
    simp_rw [mul_pow, Real.sq_sqrt (gaussianTime_nonneg p law n)]
    exact integral_conditionalLabelLaw_variance_difference p law hn label k hp
  change (∫ xw, F xw * siteGamma p law γ xw k * siteNormalizedVelocity p law γ xw k ∂M) = _
  rw [hPol]
  have hsum := integral_add (((hInt 2 0).sub (hInt 0 2)).const_mul r) ((hInt 1 1).const_mul q)
  have hdiff := integral_sub (hInt 2 0) (hInt 0 2)
  simp only [Pi.sub_apply] at hsum hdiff
  rw [hsum]
  simp_rw [integral_const_mul]
  rw [hdiff, hFactA, hFactY, hFactAY, mul_zero, add_zero,
    ← mul_sub, hvar]
  ring

/-- The middle site increment is the observed middle part under the same
endpoint convention as the entry split. -/
theorem siteLambda_eq_observedMiddlePart (hn : 0 < n) (x : UpperEntries n) :
    siteLambda p x k = observedMiddlePart s R (x k) := by
  have hc : s ≤ R :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (neg_le_neg p.ρ_lt_ν.le)
  by_cases h : R ≤ |x k|
  · simp [siteLambda, removed, largeEntryAt, observedMiddlePart, Real.rpow_eq_pow, h,
      hc.trans h, not_lt_of_ge h]
  · simp [siteLambda, removed, largeEntryAt, observedMiddlePart, middlePart,
      Real.rpow_eq_pow, h, lt_of_not_ge h]

private theorem measurable_observed_middle_part : Measurable (observedMiddlePart s R) := by
  unfold observedMiddlePart middlePart
  exact Measurable.ite (measurableSet_belowCutoff R)
    (Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const)
    measurable_const

/-- The middle amplitude factors from any measurable coefficient at the large start. -/
theorem integral_conditionalLabelLaw_large_mul_middle_function (hn : 0 < n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    {f : ℝ → ℝ} (hB : Measurable B) (hf : Measurable f) :
    (∫ xw, B (largeSiteStart p law γ xw k) * f (siteLambda p xw.1 k) ∂M) =
      (∫ xw, B (largeSiteStart p law γ xw k) ∂M) * (∫ xw, f (siteLambda p xw.1 k) ∂M) := by
  simp only [siteLambda_eq_observedMiddlePart p k hn]
  exact integral_conditionalLabelLaw_large_mul_gate_function p law label γ k hp hB
    (measurable_observed_middle_part p) hf
    (fun t ht => by simp [observedMiddlePart, not_lt_of_ge ht])

/-- `rureplace2`: the linear middle-amplitude coefficient at the large start cancels. -/
theorem integral_conditionalLabelLaw_large_mul_siteLambda_zero (hn : 0 < n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    (hB : Measurable B) :
    (∫ xw, B (largeSiteStart p law γ xw k) * siteLambda p xw.1 k ∂M) = 0 := by
  have hmean : (∫ xw, siteLambda p xw.1 k ∂M) = 0 := by
    simp only [siteLambda_eq_observedMiddlePart p k hn]
    rw [integral_conditionalLabelLaw_eval p law label k hp (measurable_observed_middle_part p)]
    apply integral_eq_zero_of_map_neg
      (cond_map_neg_eq_of_symmetric (scaledEntryLaw_map_neg law n)
        (measurableSet_labelEntrySet R (label k)) (by ext t; cases label k <;> simp [labelEntrySet, abs_neg]))
      (measurable_observed_middle_part p)
    intro t
    by_cases h₁ : |t| < R <;> by_cases h₂ : s ≤ |t| <;>
      simp [observedMiddlePart, middlePart, abs_neg, h₁, h₂]
  have h := integral_conditionalLabelLaw_large_mul_middle_function p law label γ k hn hp hB measurable_id
  simpa only [id_eq, hmean, mul_zero] using h

/-- `ufrf3`: replacing the removed coefficient by the large coefficient in
the covariance term leaves only the squared Gaussian amplitude. -/
theorem siteGamma_mul_normalizedVelocity_removed_eq_large_add {B : UpperEntries n → ℝ}
    (hn : 0 < n) (xw : Ω) :
    B (removedSiteStart p law γ xw k) * siteGamma p law γ xw k * siteNormalizedVelocity p law γ xw k =
      B (largeSiteStart p law γ xw k) * siteGamma p law γ xw k * siteNormalizedVelocity p law γ xw k +
      γ*d*(Y xw)^2 * (B (largeSiteStart p law γ xw k) - B (removedSiteStart p law γ xw k)) := by
  by_cases hA : A xw = 0
  · simp only [siteGamma, siteNormalizedVelocity, ← smallPart_eq_sub_removed, hA, mul_zero, zero_add, zero_sub]
    ring
  · have hx : |xw.1 k| < s := by
      by_contra hh
      exact hA (by simp [smallPart, hh])
    have hc : s ≤ R :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (neg_le_neg p.ρ_lt_ν.le)
    have hRU : removedSiteStart p law γ xw k = largeSiteStart p law γ xw k := by
      rw [removed_start_eq_zero_start_of_small_ne_zero p law γ k xw hA]
      simp [largeSiteStart, zeroSiteStart, largeEntryAt, Real.rpow_eq_pow,
        not_le_of_gt (hx.trans_le hc)]
    simp only [hRU, sub_self, mul_zero, add_zero]

private theorem integral_conditionalLabelLaw_removed_mul_supported_small
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    {f : ℝ → ℝ} (hB : Measurable B) (hf : Measurable f) (hsupp : ∀ t, ¬ |t| < s → f t = 0) :
    (∫ xw, B (removedSiteStart p law γ xw k) * f (xw.1 k) ∂M) =
      (∫ xw, B (zeroSiteStart p law γ k xw) ∂M) *
        (∫ t, f t ∂(cond (scaledEntryLaw law n) (labelEntrySet R (label k)))) := by
  calc
    _ = ∫ xw, B (zeroSiteStart p law γ k xw) * f (xw.1 k) ∂M := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun xw => by
        change B (removedSiteStart p law γ xw k) * f (xw.1 k) =
          B (zeroSiteStart p law γ k xw) * f (xw.1 k)
        by_cases h : |xw.1 k| < s
        · simp [removedSiteStart, zeroSiteStart, removed, Real.rpow_eq_pow, not_le_of_gt h]
        · simp only [hsupp _ h, mul_zero]
    _ = _ := integral_conditionalLabelLaw_mul_entry_coordinate p law label hp k
      (hB.comp (measurable_zero_site_start p law γ k)) hf
      (fun x w t => congrArg B (zero_start_update_first p law γ k x w t))

/-- Conditional small fourth moments factor uniformly through the removed
start by first restricting to the event that sets the site to zero. -/
theorem integral_conditionalLabelLaw_removed_mul_small_fourth_le (hn : 0 < n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    (hB : Measurable B) (hB₀ : ∀ u, 0 ≤ B u) {K : ℝ} (hK : ∀ u, B u ≤ K)
    {c : ℝ} (hc : 0 ≤ c) (hmoment : (∫ t : ℝ, t^4 ∂cond (scaledEntryLaw law n) (belowCutoff s)) ≤ c) :
    (∫ xw, B (removedSiteStart p law γ xw k) * (A xw)^4 ∂M) ≤
      c * (∫ xw, B (removedSiteStart p law γ xw k) ∂M) := by
  have _ : IsProbabilityMeasure M := cond_isProbabilityMeasure hp.ne'
  cases hlabel : label k
  · let I := belowCutoff s
    let μ := scaledEntryLaw law n
    let L := cond μ (labelEntrySet R (label k))
    let g (t : ℝ) := (smallPart s t)^4
    let q := I.indicator fun _ => (1:ℝ)
    let F (xw : Ω) := B (removedSiteStart p law γ xw k)
    let Bzero := ∫ xw, B (zeroSiteStart p law γ k xw) ∂M
    let _ : IsProbabilityMeasure L := cond_isProbabilityMeasure (labelEntrySet_ne_zero_of_label_pos p law label hp k)
    have hI : MeasurableSet I := measurableSet_belowCutoff s
    have hq : Measurable q := measurable_const.indicator hI
    have hg : Measurable g := (measurable_small_part (n := n) p).pow_const 4
    have hgsupp (t : ℝ) (ht : ¬ |t| < s) : g t = 0 := by simp [g, smallPart, ht]
    have hqsupp (t : ℝ) (ht : ¬ |t| < s) : q t = 0 := by simp [q, I, mem_belowCutoff, ht]
    have hgf := integral_conditionalLabelLaw_removed_mul_supported_small p law label γ k hp hB hg hgsupp
    have hqf := integral_conditionalLabelLaw_removed_mul_supported_small p law label γ k hp hB hq hqsupp
    have hgf' : (∫ xw, F xw * g (xw.1 k) ∂M) = Bzero * ∫ t, g t ∂L := hgf
    have hqf' : (∫ xw, F xw * q (xw.1 k) ∂M) = Bzero * ∫ t, q t ∂L := hqf
    have hsub : I ⊆ labelEntrySet R (label k) := by
      simp only [hlabel, labelEntrySet, Bool.false_eq_true, ite_false]
      have hsr : s ≤ R :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (neg_le_neg p.ρ_lt_ν.le)
      exact fun t ht => mem_belowCutoff.2 ((mem_belowCutoff.1 ht).trans_le hsr)
    have hCond : cond L I = cond μ I := by
      unfold L
      rw [cond_cond_eq_cond_inter (measurableSet_labelEntrySet R (label k)) hI, inter_eq_right.mpr hsub]
    have hgIntegral : (∫ t, g t ∂L) = L.real I * ∫ t, t^4 ∂(cond μ I) := by
      have hgate : g = I.indicator (fun t : ℝ => t^4) := by
        funext t
        by_cases ht : |t| < s <;> simp [g, smallPart, I, mem_belowCutoff, ht]
      rw [hgate, integral_indicator hI, ← measure_smul_cond_eq_restrict L hI, integral_smul_measure,
        hCond, measureReal_def, smul_eq_mul]
    have hqIntegral : (∫ t, q t ∂L) = L.real I := by
      rw [integral_indicator hI, setIntegral_const, smul_eq_mul, mul_one]
    have hF : Integrable F M := (integrable_const K).mono'
      (hB.comp (measurable_removed_site_start p law γ k)).aestronglyMeasurable (Filter.Eventually.of_forall fun xw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB₀ _)]; exact hK _)
    have hFq : Integrable (fun xw => F xw * q (xw.1 k)) M :=
      hF.mul_bdd (c := 1) (hq.comp ((measurable_pi_apply k).comp measurable_fst)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun xw => by
          by_cases ht : xw.1 k ∈ I <;> simp [q, ht])
    have hFq_le : (∫ xw, F xw * q (xw.1 k) ∂M) ≤ ∫ xw, F xw ∂M := by
      apply integral_mono hFq hF
      intro xw
      by_cases ht : xw.1 k ∈ I
      · simp [q, ht]
      · simpa [q, ht] using hB₀ (removedSiteStart p law γ xw k)
    have hBzero : 0 ≤ Bzero := integral_nonneg fun xw => hB₀ _
    change (∫ xw, F xw * g (xw.1 k) ∂M) ≤ _
    calc
      _ = Bzero * (L.real I * ∫ t, t^4 ∂(cond μ I)) := by rw [hgf', hgIntegral]
      _ ≤ Bzero * (L.real I * c) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmoment (by positivity)) hBzero
      _ = c * (∫ xw, F xw * q (xw.1 k) ∂M) := by rw [hqf', hqIntegral]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hFq_le hc
  · have hA := ae_small_zero_of_large_label p law label k hn hlabel
    have hz : (∫ xw, B (removedSiteStart p law γ xw k) * (A xw)^4 ∂M) = 0 := by
      rw [← integral_zero (μ := M) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [hA] with xw hx
      simp only [hx, zero_pow (by decide : (4:ℕ) ≠ 0), mul_zero]
    rw [hz]
    exact mul_nonneg hc (integral_nonneg fun xw => hB₀ _)

/-- `l:final1`, `Proofm1`: a nonnegative removed-start coefficient times the
fourth power of the two amplitudes is controlled by its own expectation.
The small contribution uses the truncated fourth moment and the Gaussian
contribution uses the exact one-site variance. -/
theorem integral_conditionalLabelLaw_removed_mul_fourth_amplitude_le (hn : 0 < n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    (hB : Measurable B) (hB₀ : ∀ u, 0 ≤ B u) {K : ℝ} (hK : ∀ u, B u ≤ K)
    {c : ℝ} (hc : 0 ≤ c) (hmoment : (∫ t : ℝ, t^4 ∂cond (scaledEntryLaw law n) (belowCutoff s)) ≤ c) :
    (∫ xw, B (removedSiteStart p law γ xw k) * (|A xw| + |Y xw|)^4 ∂M) ≤
      8 * (c + 3*(gaussianTime p law n * (goeCoordinateVariance k : ℝ))^2) *
        (∫ xw, B (removedSiteStart p law γ xw k) ∂M) := by
  let F (xw : Ω) := B (removedSiteStart p law γ xw k)
  let f (xw : Ω) := F xw * (|A xw| + |Y xw|)^4
  let g (xw : Ω) := 8*(F xw*(A xw)^4 + F xw*(Y xw)^4)
  have hF : Measurable F := hB.comp (measurable_removed_site_start p law γ k)
  have hFn (xw : Ω) : ‖F xw‖ ≤ K := by rw [Real.norm_eq_abs, abs_of_nonneg (hB₀ _)]; exact hK _
  have hf : Measurable f := by
    have ha := measurable_site_small p k
    have hy := measurable_site_noise p law k
    dsimp only [f]
    fun_prop
  have hA : Integrable (fun xw => F xw*(A xw)^4) M := by
    simpa only [pow_zero, mul_one] using integrable_weighted_monomial p law label k hp hF hFn 4 0
  have hY : Integrable (fun xw => F xw*(Y xw)^4) M := by
    simpa only [pow_zero, mul_one] using integrable_weighted_monomial p law label k hp hF hFn 0 4
  have hg : Integrable g M := by simpa only [g, Pi.add_apply] using (hA.add hY).const_mul (8:ℝ)
  have hPt (xw : Ω) : f xw ≤ g xw := by
    let a := |A xw|
    let b := |Y xw|
    have h1 : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a-b)]
    have h2 : (a^2+b^2)^2 ≤ 2*(a^4+b^4) := by nlinarith only [sq_nonneg (a^2-b^2)]
    have hab : (a+b)^4 ≤ 8*(a^4+b^4) := calc
      _ = ((a+b)^2)^2 := by ring
      _ ≤ (2*(a^2+b^2))^2 := pow_le_pow_left₀ (by positivity) h1 _
      _ = 4*(a^2+b^2)^2 := by ring
      _ ≤ _ := by linarith only [h2]
    change F xw*(a+b)^4 ≤ g xw
    refine (mul_le_mul_of_nonneg_left hab (hB₀ _)).trans_eq ?_
    have h4 : Even (4:ℕ) := by decide
    simp only [a, b, g, h4.pow_abs]
    ring
  have hfi : Integrable f M := hg.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun xw => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hB₀ _) (by positivity))]; exact hPt xw)
  have hAmean := integral_conditionalLabelLaw_removed_mul_small_fourth_le p law label γ k hn hp hB hB₀ hK hc hmoment
  have hYmean : (∫ xw, F xw*(Y xw)^4 ∂M) =
      (∫ xw, F xw ∂M) * (3*(gaussianTime p law n * (goeCoordinateVariance k : ℝ))^2) := by
    have hFact := integral_conditionalLabelLaw_mul_goe_coordinate p law label hp k hF
      (show Measurable (fun t : ℝ => (σ*t)^4) by fun_prop)
      (fun x w t => congrArg B (removed_start_update_second p law γ k x w t))
    have hG4 : (∫ t : ℝ, t^4 ∂gaussianReal 0 (goeCoordinateVariance k)) =
        3 * (goeCoordinateVariance k : ℝ)^2 := by
      simpa using integral_gaussianReal_pow_even (goeCoordinateVariance k) 2
    have hs : σ^4 = (gaussianTime p law n)^2 := by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (gaussianTime_nonneg p law n)]
    rw [hFact]
    simp_rw [mul_pow, integral_const_mul, hG4, hs]
    ring
  change (∫ xw, f xw ∂M) ≤ _
  calc
    _ ≤ ∫ xw, g xw ∂M := integral_mono hfi hg hPt
    _ = 8*((∫ xw, F xw*(A xw)^4 ∂M) + ∫ xw, F xw*(Y xw)^4 ∂M) := by
      rw [integral_const_mul, integral_add hA hY]
    _ ≤ _ := by
      rw [hYmean]
      change (∫ xw, F xw*(A xw)^4 ∂M) ≤ c*(∫ xw, F xw ∂M) at hAmean
      linarith only [hAmean]

/-- `rureplace2`: the middle and Gaussian squares both factor out of a
large-start coefficient under the exact label measure. -/
theorem integral_conditionalLabelLaw_large_mul_middle_sq_noise_sq (hn : 0 < n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    (hB : Measurable B) :
    (∫ xw, B (largeSiteStart p law γ xw k) * siteLambda p xw.1 k ^ 2 * (Y xw)^2 ∂M) =
      (∫ xw, B (largeSiteStart p law γ xw k) ∂M) *
        (∫ xw, siteLambda p xw.1 k ^ 2 ∂M) * (gaussianTime p law n * (goeCoordinateVariance k : ℝ)) := by
  let F (xw : Ω) := B (largeSiteStart p law γ xw k) * siteLambda p xw.1 k ^ 2
  have hΛ : Measurable (fun xw : Ω => siteLambda p xw.1 k) := by
    simp only [siteLambda_eq_observedMiddlePart p k hn]
    exact (measurable_observed_middle_part (n := n) p).comp ((measurable_pi_apply k).comp measurable_fst)
  have hF : Measurable F := (hB.comp (measurable_large_site_start p law γ k)).mul (hΛ.pow_const 2)
  have hFact := integral_conditionalLabelLaw_mul_goe_coordinate p law label hp k hF
    (show Measurable (fun t : ℝ => (σ*t)^2) by fun_prop)
    (fun x w t => congrArg (fun a => B a * siteLambda p x k ^ 2)
      (large_start_update_second p law γ k x w t))
  have hG2 : (∫ t : ℝ, (σ*t)^2 ∂gaussianReal 0 (goeCoordinateVariance k)) =
      gaussianTime p law n * (goeCoordinateVariance k : ℝ) := by
    simp_rw [mul_pow, integral_const_mul, Real.sq_sqrt (gaussianTime_nonneg p law n)]
    have h : (∫ t : ℝ, t^2 ∂gaussianReal 0 (goeCoordinateVariance k)) =
        (goeCoordinateVariance k : ℝ) := by
      simpa using integral_gaussianReal_pow_even (goeCoordinateVariance k) 1
    rw [h]
  have hΛ2 := integral_conditionalLabelLaw_large_mul_middle_function p law label γ k hn hp hB
    (show Measurable (fun t : ℝ => t ^ 2) by fun_prop)
  change (∫ xw, F xw * (Y xw)^2 ∂M) = _
  rw [hFact, hG2]
  exact congrArg (fun a => a * (gaussianTime p law n * (goeCoordinateVariance k : ℝ))) hΛ2

/-- The normalized velocity is measurable in the original entry and GOE arrays. -/
theorem measurable_siteNormalizedVelocity :
    Measurable (fun xw : Ω => siteNormalizedVelocity p law γ xw k) := by
  simp_rw [siteNormalizedVelocity, ← smallPart_eq_sub_removed]
  exact (measurable_const.mul (measurable_site_small p k)).sub
    (measurable_const.mul (measurable_site_noise p law k))

/-- The one-site Gaussian replacement increment is measurable. -/
theorem measurable_siteGamma : Measurable (fun xw : Ω => siteGamma p law γ xw k) := by
  simp_rw [siteGamma, ← smallPart_eq_sub_removed, mul_assoc]
  exact (measurable_const.mul (measurable_site_small p k)).add
    (measurable_const.mul (measurable_site_noise p law k))

/-- The one-site middle replacement increment is measurable. -/
theorem measurable_siteLambda (hn : 0 < n) : Measurable (fun xw : Ω => siteLambda p xw.1 k) := by
  simp only [siteLambda_eq_observedMiddlePart p k hn]
  exact (measurable_observed_middle_part (n := n) p).comp ((measurable_pi_apply k).comp measurable_fst)

/-- The linear middle term still vanishes when multiplied by the independent
squared Gaussian amplitude. -/
theorem integral_conditionalLabelLaw_large_mul_middle_noise_sq_zero (hn : 0 < n)
    (hp : 0 < jointWithGOE law n (labelClass p label)) {B : UpperEntries n → ℝ}
    (hB : Measurable B) :
    (∫ xw, B (largeSiteStart p law γ xw k) * siteLambda p xw.1 k * (Y xw)^2 ∂M) = 0 := by
  let F (xw : Ω) := B (largeSiteStart p law γ xw k) * siteLambda p xw.1 k
  have hF : Measurable F := (hB.comp (measurable_large_site_start p law γ k)).mul (measurable_siteLambda p k hn)
  have hFact := integral_conditionalLabelLaw_mul_goe_coordinate p law label hp k hF
    (show Measurable (fun t : ℝ => (σ*t)^2) by fun_prop)
    (fun x w t => congrArg (fun u => B u * siteLambda p x k)
      (large_start_update_second p law γ k x w t))
  change (∫ xw, F xw * (Y xw)^2 ∂M) = _
  rw [hFact, show (∫ xw, F xw ∂M) = 0 from
    integral_conditionalLabelLaw_large_mul_siteLambda_zero p law label γ k hn hp hB, zero_mul]

end FixedSite

end LevyProbe
