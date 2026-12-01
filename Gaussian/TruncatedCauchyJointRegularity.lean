module

public import Gaussian.TruncatedCauchyGenerator
import Gaussian.TruncatedCauchyFourierMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Joint positive-time regularity of the cutoff heat density and its partial derivatives. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LevyProbe

private def cauchyAngularFrequency (ξ : ℝ) : ℝ := 2*Real.pi*ξ

private def cauchyAngularSymbol (density cutoff ξ : ℝ) : ℝ :=
  truncatedCauchySymbol density cutoff (cauchyAngularFrequency ξ)

private def cauchyFourierMoment (density cutoff : ℝ) (m k : ℕ) (time x ξ : ℝ) : ℝ :=
  (-cauchyAngularSymbol density cutoff ξ)^m * (cauchyAngularFrequency ξ)^k *
    Real.cos (cauchyAngularFrequency ξ*x+(k : ℝ)*Real.pi/2) *
    Real.exp (-time*cauchyAngularSymbol density cutoff ξ)

private def cauchyFourierMomentMajorant (density cutoff : ℝ) (m k : ℕ) (time ξ : ℝ) : ℝ :=
  (cauchyAngularSymbol density cutoff ξ)^m * |cauchyAngularFrequency ξ|^k *
    Real.exp (-time*cauchyAngularSymbol density cutoff ξ)

private theorem continuous_cauchyAngularFrequency : Continuous cauchyAngularFrequency := by
  unfold cauchyAngularFrequency
  fun_prop

private theorem continuous_cauchyAngularSymbol (density : ℝ) {cutoff : ℝ} (hCutoff : 0 ≤ cutoff) :
    Continuous (cauchyAngularSymbol density cutoff) :=
  (continuous_truncatedCauchySymbol density hCutoff).comp continuous_cauchyAngularFrequency

private theorem continuous_cauchyFourierMoment_frequency (density : ℝ) {cutoff : ℝ}
    (hCutoff : 0 ≤ cutoff) (m k : ℕ) (time x : ℝ) :
    Continuous (cauchyFourierMoment density cutoff m k time x) := by
  unfold cauchyFourierMoment
  have hψ := continuous_cauchyAngularSymbol density hCutoff
  have hω := continuous_cauchyAngularFrequency
  fun_prop

private theorem norm_cauchyFourierMoment_le_majorant {density cutoff lower time : ℝ}
    (hDensity : 0 ≤ density) (hCutoff : 0 ≤ cutoff) (hTime : lower ≤ time) (m k : ℕ) (x ξ : ℝ) :
    ‖cauchyFourierMoment density cutoff m k time x ξ‖ ≤
      cauchyFourierMomentMajorant density cutoff m k lower ξ := by
  let ψ := cauchyAngularSymbol density cutoff ξ
  let ω := cauchyAngularFrequency ξ
  have hψ : 0 ≤ ψ := truncatedCauchySymbol_nonneg hDensity hCutoff _
  have hA : 0 ≤ ψ^m * |ω|^k := by positivity
  have hExp : Real.exp (-time*ψ) ≤ Real.exp (-lower*ψ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hTime) hψ)
  change ‖(-ψ)^m*ω^k*Real.cos (ω*x+(k : ℝ)*Real.pi/2)*Real.exp (-time*ψ)‖ ≤ _
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hψ, Real.abs_exp]
  calc
    _ ≤ (ψ^m * |ω|^k) * Real.exp (-time*ψ) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA (Real.abs_cos_le_one _)) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp hA

private theorem integrable_cauchyFourierMomentMajorant {time density cutoff : ℝ}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (m k : ℕ) :
    Integrable (cauchyFourierMomentMajorant density cutoff m k time) := by
  have hScale : 2*Real.pi ≠ 0 := by positivity
  have hB₀ := integrable_abs_pow_mul_truncatedCauchyExp hTime hDensity hCutoff (2*m+k)
  have hB := (hB₀.comp_mul_left' hScale).const_mul ((density*cutoff)^m)
  have hψ := continuous_cauchyAngularSymbol density hCutoff.le
  have hω := continuous_cauchyAngularFrequency
  refine hB.mono' (by unfold cauchyFourierMomentMajorant; fun_prop) ?_
  filter_upwards with ξ
  let ψ := cauchyAngularSymbol density cutoff ξ
  let ω := cauchyAngularFrequency ξ
  have hψnonneg : 0 ≤ ψ := truncatedCauchySymbol_nonneg hDensity.le hCutoff.le _
  have hψle : ψ ≤ (density*cutoff)*|ω|^2 := calc
    _ ≤ density*ω^2*cutoff := truncatedCauchySymbol_le hDensity.le hCutoff.le ω
    _ = _ := by rw [sq_abs]; ring
  change ‖ψ^m*|ω|^k*Real.exp (-time*ψ)‖ ≤ (density*cutoff)^m*(|ω|^(2*m+k)*Real.exp (-time*ψ))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((density*cutoff)*|ω|^2)^m*|ω|^k*Real.exp (-time*ψ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hψnonneg hψle _) (by positivity))
        (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring

private theorem integrable_cauchyFourierMoment {time density cutoff : ℝ}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (m k : ℕ) (x : ℝ) :
    Integrable (cauchyFourierMoment density cutoff m k time x) :=
  (integrable_cauchyFourierMomentMajorant hTime hDensity hCutoff m k).mono'
    (continuous_cauchyFourierMoment_frequency density hCutoff.le m k time x).aestronglyMeasurable
    (ae_of_all _ <| norm_cauchyFourierMoment_le_majorant hDensity.le hCutoff.le le_rfl m k x)

private theorem hasDerivAt_cauchyFourierMoment_space (density cutoff : ℝ) (m k : ℕ)
    (time x ξ : ℝ) :
    HasDerivAt (fun y => cauchyFourierMoment density cutoff m k time y ξ)
      (cauchyFourierMoment density cutoff m (k+1) time x ξ) x := by
  let ψ := cauchyAngularSymbol density cutoff ξ
  let ω := cauchyAngularFrequency ξ
  let θ (y : ℝ) := ω*y+(k : ℝ)*Real.pi/2
  have hTheta : HasDerivAt θ ω x := by
    simpa only [θ, id_eq, mul_one] using ((hasDerivAt_id x).const_mul ω).add_const ((k : ℝ)*Real.pi/2)
  have hCos := (Real.hasDerivAt_cos (θ x)).comp x hTheta
  change HasDerivAt (fun y => (-ψ)^m*ω^k*Real.cos (θ y)*Real.exp (-time*ψ)) _ x
  convert (hCos.const_mul ((-ψ)^m*ω^k)).mul_const (Real.exp (-time*ψ)) using 1
  · rfl
  · change (-ψ)^m*ω^(k+1)*Real.cos (ω*x+((k+1 : ℕ) : ℝ)*Real.pi/2)*Real.exp (-time*ψ) = _
    rw [show ω*x+((k+1 : ℕ) : ℝ)*Real.pi/2 = θ x+Real.pi/2 by dsimp [θ]; rw [Nat.cast_add, Nat.cast_one]; ring,
      Real.cos_add_pi_div_two, pow_succ]
    ring

private theorem hasDerivAt_cauchyFourierMoment_time (density cutoff : ℝ) (m k : ℕ)
    (time x ξ : ℝ) :
    HasDerivAt (fun s => cauchyFourierMoment density cutoff m k s x ξ)
      (cauchyFourierMoment density cutoff (m+1) k time x ξ) time := by
  let ψ := cauchyAngularSymbol density cutoff ξ
  let ω := cauchyAngularFrequency ξ
  let A := (-ψ)^m*ω^k*Real.cos (ω*x+(k : ℝ)*Real.pi/2)
  have hArg : HasDerivAt (fun s : ℝ => -s*ψ) (-ψ) time := by
    simpa only [Pi.neg_apply, id_eq, neg_one_mul] using (hasDerivAt_id time).neg.mul_const ψ
  have hExp := (Real.hasDerivAt_exp (-time*ψ)).comp time hArg
  change HasDerivAt (fun s => A*Real.exp (-s*ψ)) _ time
  convert hExp.const_mul A using 1
  · rfl
  · change (-ψ)^(m+1)*ω^k*Real.cos (ω*x+(k : ℝ)*Real.pi/2)*Real.exp (-time*ψ) = _
    rw [pow_succ]
    dsimp only [A]
    ring

private theorem hasDerivAt_integral_cauchyFourierMoment_space {time density cutoff : ℝ}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (m k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∫ ξ, cauchyFourierMoment density cutoff m k time y ξ)
      (∫ ξ, cauchyFourierMoment density cutoff m (k+1) time x ξ) x := by
  let F (y : ℝ) := cauchyFourierMoment density cutoff m k time y
  let F' (y : ℝ) := cauchyFourierMoment density cutoff m (k+1) time y
  have hMeas (y : ℝ) : AEStronglyMeasurable (F y) volume :=
    (continuous_cauchyFourierMoment_frequency density hCutoff.le m k time y).aestronglyMeasurable
  have hMeas' : AEStronglyMeasurable (F' x) volume :=
    (continuous_cauchyFourierMoment_frequency density hCutoff.le m (k+1) time x).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ)) (F := F) (F' := F') (s := univ)
    (bound := cauchyFourierMomentMajorant density cutoff m (k+1) time)
    univ_mem (Eventually.of_forall hMeas) (integrable_cauchyFourierMoment hTime hDensity hCutoff m k x) hMeas'
    (ae_of_all _ fun ξ y _ => norm_cauchyFourierMoment_le_majorant hDensity.le hCutoff.le le_rfl m (k+1) y ξ)
    (integrable_cauchyFourierMomentMajorant hTime hDensity hCutoff m (k+1))
    (ae_of_all _ fun ξ y _ => hasDerivAt_cauchyFourierMoment_space density cutoff m k time y ξ)).2

private theorem hasDerivAt_integral_cauchyFourierMoment_time {time density cutoff : ℝ}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (m k : ℕ) (x : ℝ) :
    HasDerivAt (fun s => ∫ ξ, cauchyFourierMoment density cutoff m k s x ξ)
      (∫ ξ, cauchyFourierMoment density cutoff (m+1) k time x ξ) time := by
  let F (s : ℝ) := cauchyFourierMoment density cutoff m k s x
  let F' (s : ℝ) := cauchyFourierMoment density cutoff (m+1) k s x
  have hMeas (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    (continuous_cauchyFourierMoment_frequency density hCutoff.le m k s x).aestronglyMeasurable
  have hMeas' : AEStronglyMeasurable (F' time) volume :=
    (continuous_cauchyFourierMoment_frequency density hCutoff.le (m+1) k time x).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ)) (F := F) (F' := F') (s := Ioi (time/2))
    (bound := cauchyFourierMomentMajorant density cutoff (m+1) k (time/2))
    (Ioi_mem_nhds (half_lt_self hTime)) (Eventually.of_forall hMeas)
    (integrable_cauchyFourierMoment hTime hDensity hCutoff m k x) hMeas'
    (ae_of_all _ fun ξ s hs => norm_cauchyFourierMoment_le_majorant hDensity.le hCutoff.le hs.le (m+1) k x ξ)
    (integrable_cauchyFourierMomentMajorant (half_pos hTime) hDensity hCutoff (m+1) k)
    (ae_of_all _ fun ξ s _ => hasDerivAt_cauchyFourierMoment_time density cutoff m k s x ξ)).2

private theorem iteratedDeriv_truncatedCauchyLebesgueDensity_eq_moment {time : ℝ} {density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (truncatedCauchyLebesgueDensity (Real.toNNReal time) density cutoff) x =
      ∫ ξ, cauchyFourierMoment density cutoff 0 k time x ξ := by
  have hTimeNN : 0 < Real.toNNReal time := Real.toNNReal_pos.mpr hTime
  have hDensity' : 0 < (density : ℝ) := hDensity
  have hCutoff' : 0 < (cutoff : ℝ) := hCutoff
  induction k generalizing x with
  | zero =>
    rw [iteratedDeriv_zero, truncatedCauchyLebesgueDensity_eq_integral_cos hTimeNN hDensity hCutoff x]
    simp only [cauchyFourierMoment, cauchyAngularSymbol, cauchyAngularFrequency,
      Real.coe_toNNReal _ hTime.le, Nat.cast_zero, zero_mul, zero_div, add_zero, pow_zero, one_mul]
  | succ k hk =>
    rw [iteratedDeriv_succ, funext hk]
    exact (hasDerivAt_integral_cauchyFourierMoment_space hTime hDensity' hCutoff' 0 k x).deriv

private theorem iteratedDeriv_time_space_truncatedCauchyLebesgueDensity_eq_moment
    {time : ℝ} {density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (m k : ℕ) (x : ℝ) :
    iteratedDeriv m (fun s => iteratedDeriv k
      (truncatedCauchyLebesgueDensity (Real.toNNReal s) density cutoff) x) time =
      ∫ ξ, cauchyFourierMoment density cutoff m k time x ξ := by
  have hDensity' : 0 < (density : ℝ) := hDensity
  have hCutoff' : 0 < (cutoff : ℝ) := hCutoff
  induction m generalizing time with
  | zero =>
    rw [iteratedDeriv_zero]
    exact iteratedDeriv_truncatedCauchyLebesgueDensity_eq_moment hTime hDensity hCutoff k x
  | succ m hm =>
    have hEq : iteratedDeriv m (fun s => iteratedDeriv k
        (truncatedCauchyLebesgueDensity (Real.toNNReal s) density cutoff) x) =ᶠ[𝓝 time]
        (fun s => ∫ ξ, cauchyFourierMoment density cutoff m k s x ξ) := by
      filter_upwards [Ioi_mem_nhds hTime] with s hs using hm hs
    rw [iteratedDeriv_succ]
    have h := hasDerivAt_integral_cauchyFourierMoment_time hTime hDensity' hCutoff' m k x
    exact (h.congr_of_eventuallyEq hEq).deriv

/-- The mixed partial derivative with `k` space derivatives followed by `m`
time derivatives, evaluated at a positive time. -/
def truncatedCauchyMixedPartial (density cutoff : ℝ≥0) (m k : ℕ) (time x : ℝ) : ℝ :=
  iteratedDeriv m (fun s => iteratedDeriv k
    (truncatedCauchyLebesgueDensity (Real.toNNReal s) density cutoff) x) time

@[simp] theorem truncatedCauchyMixedPartial_zero_time (density cutoff : ℝ≥0)
    (k : ℕ) (time x : ℝ) :
    truncatedCauchyMixedPartial density cutoff 0 k time x =
      iteratedDeriv k (truncatedCauchyLebesgueDensity (Real.toNNReal time) density cutoff) x := by
  simp only [truncatedCauchyMixedPartial, iteratedDeriv_zero]

theorem hasDerivAt_space_truncatedCauchyMixedPartial
    {time : ℝ} {density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density)
    (hCutoff : 0 < cutoff) (m k : ℕ) (x : ℝ) :
    HasDerivAt (truncatedCauchyMixedPartial density cutoff m k time)
      (truncatedCauchyMixedPartial density cutoff m (k+1) time x) x := by
  have hEq (j : ℕ) (y : ℝ) : truncatedCauchyMixedPartial density cutoff m j time y =
      ∫ ξ, cauchyFourierMoment density cutoff m j time y ξ :=
    iteratedDeriv_time_space_truncatedCauchyLebesgueDensity_eq_moment hTime hDensity hCutoff m j y
  rw [funext (hEq k), hEq (k+1) x]
  exact hasDerivAt_integral_cauchyFourierMoment_space hTime hDensity hCutoff m k x

theorem hasDerivAt_time_truncatedCauchyMixedPartial
    {time : ℝ} {density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density)
    (hCutoff : 0 < cutoff) (m k : ℕ) (x : ℝ) :
    HasDerivAt (fun s => truncatedCauchyMixedPartial density cutoff m k s x)
      (truncatedCauchyMixedPartial density cutoff (m+1) k time x) time := by
  have hEq {s : ℝ} (hs : 0 < s) (j : ℕ) : truncatedCauchyMixedPartial density cutoff j k s x =
      ∫ ξ, cauchyFourierMoment density cutoff j k s x ξ :=
    iteratedDeriv_time_space_truncatedCauchyLebesgueDensity_eq_moment hs hDensity hCutoff j k x
  have hNear : (fun s => truncatedCauchyMixedPartial density cutoff m k s x) =ᶠ[𝓝 time]
      (fun s => ∫ ξ, cauchyFourierMoment density cutoff m k s x ξ) := by
    filter_upwards [Ioi_mem_nhds hTime] with s hs using hEq hs m
  rw [hEq hTime (m+1)]
  exact (hasDerivAt_integral_cauchyFourierMoment_time hTime hDensity hCutoff m k x).congr_of_eventuallyEq hNear

/-- Bounds on all mixed derivatives are uniform in space and at times above
a fixed positive lower endpoint. -/
theorem exists_abs_truncatedCauchyMixedPartial_le {lower : ℝ} {density cutoff : ℝ≥0}
    (hLower : 0 < lower) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (m k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t x : ℝ, lower ≤ t →
      |truncatedCauchyMixedPartial density cutoff m k t x| ≤ M := by
  have hDensity' : 0 < (density : ℝ) := hDensity
  have hCutoff' : 0 < (cutoff : ℝ) := hCutoff
  let B := cauchyFourierMomentMajorant density cutoff m k lower
  have hInt := integrable_cauchyFourierMomentMajorant hLower hDensity' hCutoff' m k
  have hNonneg (ξ : ℝ) : 0 ≤ B ξ := by
    have hψ : 0 ≤ cauchyAngularSymbol density cutoff ξ :=
      truncatedCauchySymbol_nonneg hDensity'.le hCutoff'.le _
    dsimp only [B, cauchyFourierMomentMajorant]
    positivity
  refine ⟨∫ ξ, B ξ, integral_nonneg hNonneg, ?_⟩
  intro t x ht
  have hTime := hLower.trans_le ht
  unfold truncatedCauchyMixedPartial
  rw [iteratedDeriv_time_space_truncatedCauchyLebesgueDensity_eq_moment hTime hDensity hCutoff]
  let F := cauchyFourierMoment density cutoff m k t x
  have hF := integrable_cauchyFourierMoment hTime hDensity' hCutoff' m k x
  exact (norm_integral_le_integral_norm F).trans (integral_mono hF.norm hInt
    (norm_cauchyFourierMoment_le_majorant hDensity'.le hCutoff'.le ht m k x))

/-- `universalityperturbation2`: all mixed partial derivatives, with the
time derivatives applied after the spatial ones, are jointly continuous on
positive times. In particular this supplies the partial regularity for LSY
v4 (3.121). -/
theorem continuousOn_truncatedCauchyMixedPartial
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff) (m k : ℕ) :
    ContinuousOn (fun a : ℝ×ℝ => truncatedCauchyMixedPartial density cutoff m k a.1 a.2)
      {a : ℝ×ℝ | 0 < a.1} := by
  have hDensity' : 0 < (density : ℝ) := hDensity
  have hCutoff' : 0 < (cutoff : ℝ) := hCutoff
  intro a ha
  have ht : 0 < a.1 := ha
  let F (b : ℝ×ℝ) := cauchyFourierMoment density cutoff m k b.1 b.2
  let B := cauchyFourierMomentMajorant density cutoff m k (a.1/2)
  have hNear : ∀ᶠ b : ℝ×ℝ in 𝓝 a, a.1/2 < b.1 :=
    continuous_fst.continuousAt (Ioi_mem_nhds (half_lt_self ht))
  have hMeas (b : ℝ×ℝ) : AEStronglyMeasurable (F b) volume :=
    (continuous_cauchyFourierMoment_frequency density hCutoff'.le m k b.1 b.2).aestronglyMeasurable
  have hBound : ∀ᶠ b in 𝓝 a, ∀ᵐ ξ ∂volume, ‖F b ξ‖ ≤ B ξ :=
    hNear.mono fun b hb => ae_of_all _ fun ξ =>
      norm_cauchyFourierMoment_le_majorant hDensity'.le hCutoff'.le hb.le m k b.2 ξ
  have hLimit (ξ : ℝ) : Continuous (fun b : ℝ×ℝ => F b ξ) := by
    unfold F cauchyFourierMoment
    fun_prop
  have hCont : ContinuousAt (fun b => ∫ ξ, F b ξ) a :=
    tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hMeas) hBound
      (integrable_cauchyFourierMomentMajorant (half_pos ht) hDensity' hCutoff' m k)
      (ae_of_all _ fun ξ => (hLimit ξ).continuousAt)
  exact hCont.continuousWithinAt.congr (fun b hb =>
    iteratedDeriv_time_space_truncatedCauchyLebesgueDensity_eq_moment hb hDensity hCutoff m k b.2)
    (iteratedDeriv_time_space_truncatedCauchyLebesgueDensity_eq_moment ht hDensity hCutoff m k a.2)

end LevyProbe
