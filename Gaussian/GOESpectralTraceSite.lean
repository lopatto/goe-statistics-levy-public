module

public import Gaussian.GOESpectralTraceTaylor
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The real upper-coordinate derivative of the spectral statistic. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Matrix Topology

namespace LevyProbe

private theorem complexifiedMatrix_addAtSite_sub {n : ℕ}
    (w : UpperEntries n) (k : UpperIndex n) (u : ℝ) :
    complexifiedMatrix (addAtSite w k u) - complexifiedMatrix w = (u : ℂ) • siteMatrix k := by
  ext i j
  let p := upperSiteOfPair i j
  change ((w p + (if p = k then u else 0) : ℝ) : ℂ) - (w p : ℂ) =
    (u : ℂ) * (if p = k then 1 else 0)
  rw [Complex.ofReal_add, add_sub_cancel_left]
  by_cases hp : p = k <;> simp [hp]

private theorem sum_sq_symmetricFill_addAtSite_sub_le {n : ℕ}
    (w : UpperEntries n) (k : UpperIndex n) (u : ℝ) :
    (∑ i, ∑ j, (symmetricFill (addAtSite w k u) i j - symmetricFill w i j)^2) ≤
      (n : ℝ)^2 * u^2 := by
  have h (i j : Fin n) :
      (symmetricFill (addAtSite w k u) i j - symmetricFill w i j)^2 ≤ u^2 := by
    let p := upperSiteOfPair i j
    change (w p + (if p = k then u else 0) - w p)^2 ≤ u^2
    rw [add_sub_cancel_left]
    by_cases hp : p = k <;> simp [hp, sq_nonneg]
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, u^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

private theorem trace_mul_siteMatrix_eq_of_symmetric {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i j, A i j = A j i) (k : UpperIndex n) :
    Matrix.trace (A * siteMatrix k) =
      (if k.val.1 = k.val.2 then 1 else 2) * A k.val.1 k.val.2 := by
  let i := k.val.1
  let j := k.val.2
  have h (a : Fin n) : (A * siteMatrix k) a a =
      (if j = a then A a i else 0) + (if i = j then 0 else (if i = a then A a j else 0)) := by
    simpa only [Matrix.mul_one, Matrix.one_apply, mul_ite, mul_one, mul_zero] using
      mul_siteMatrix_mul_apply A (1 : Matrix (Fin n) (Fin n) ℂ) k a a
  change (∑ a, (A * siteMatrix k) a a) = (if i = j then 1 else 2) * A i j
  simp_rw [h, Finset.sum_add_distrib]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, hA j i]
    ring

/-- The coefficient of the real derivative along one independent symmetric
upper coordinate. A diagonal direction appears once and an off-diagonal
direction appears twice. -/
def shiftSpectralStatisticSiteDerivative {n : ℕ} (f : ℝ → ℝ)
    (k : UpperIndex n) (w : UpperEntries n) : ℝ :=
  (if k.val.1 = k.val.2 then 1 else 2) *
    (realSymmetricSpectralMultiplier w
      (fun i => Complex.ofReal (deriv f (eigenvalue w i))) k.val.1 k.val.2).re

/-- The derivative at zero in the real symmetric site direction for a
twice continuously differentiable spectral statistic. -/
theorem hasDerivAt_shiftSpectralStatistic_addAtSite_zero {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : ∀ x, |deriv (deriv f) x| ≤ C)
    (w : UpperEntries n) (k : UpperIndex n) :
    HasDerivAt (fun u => shiftSpectralStatistic f (addAtSite w k u))
      (shiftSpectralStatisticSiteDerivative f k w) 0 := by
  let F (u : ℝ) := shiftSpectralStatistic f (addAtSite w k u)
  let A := realSymmetricSpectralMultiplier w (fun i => Complex.ofReal (deriv f (eigenvalue w i)))
  let d := shiftSpectralStatisticSiteDerivative f k w
  let K := (C / 2) * (n : ℝ)^2
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hz : addAtSite w k 0 = w := by funext l; simp [addAtSite]
  have hF₀ : F 0 = shiftSpectralStatistic f w := congrArg (shiftSpectralStatistic f) hz
  have hLin (u : ℝ) :
      (Matrix.trace (A * (complexifiedMatrix (addAtSite w k u) - complexifiedMatrix w))).re =
        u * d := by
    rw [complexifiedMatrix_addAtSite_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_mul_siteMatrix_eq_of_symmetric A (realSymmetricSpectralMultiplier_symmetric w _) k]
    unfold d shiftSpectralStatisticSiteDerivative
    by_cases hk : k.val.1 = k.val.2
    · simp [hk, A, Complex.mul_re]
    · simp [hk, A, Complex.mul_re]
  have hRem (u : ℝ) : |F u - F 0 - u * d| ≤ K * u^2 := by
    have hT := abs_shiftSpectralStatistic_sub_linearization_le hf hC w (addAtSite w k u)
    change |F u - shiftSpectralStatistic f w -
      (Matrix.trace (A * (complexifiedMatrix (addAtSite w k u) - complexifiedMatrix w))).re| ≤ _ at hT
    rw [hF₀, ← hLin]
    refine hT.trans ?_
    calc
      _ ≤ (C / 2) * ((n : ℝ)^2 * u^2) :=
        mul_le_mul_of_nonneg_left (sum_sq_symmetricFill_addAtSite_sub_le w k u) (by positivity)
      _ = _ := by simp only [K, mul_assoc]
  change HasDerivAt F d 0
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hSmall : Tendsto (fun u : ℝ => K * |u|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => K * |u|) 0 :=
      (continuous_const.mul continuous_abs).continuousAt
    simpa only [abs_zero, mul_zero] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hSmall
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu₀ : u ≠ 0 := hu
  rw [Real.norm_eq_abs, slope_def_field, sub_zero]
  have hAlg : (F u - F 0) / u - d = (F u - F 0 - u * d) / u := by
    field_simp [hu₀]
  rw [hAlg, abs_div]
  calc
    _ ≤ K * u^2 / |u| := div_le_div_of_nonneg_right (hRem u) (abs_nonneg _)
    _ = _ := by
      rw [← sq_abs u, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ (abs_pos.mpr hu₀).ne']

/-- Replacing an upper coordinate has the same directional derivative at
every real coordinate value. -/
theorem hasDerivAt_shiftSpectralStatistic_update {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : ∀ x, |deriv (deriv f) x| ≤ C)
    (w : UpperEntries n) (k : UpperIndex n) (t : ℝ) :
    HasDerivAt (fun u => shiftSpectralStatistic f (Function.update w k u))
      (shiftSpectralStatisticSiteDerivative f k (Function.update w k t)) t := by
  let v := Function.update w k t
  have hUpdate (u : ℝ) : addAtSite v k (u - t) = Function.update w k u := by
    funext l
    by_cases hl : l = k <;> simp [v, addAtSite, hl]
  have hd := hasDerivAt_shiftSpectralStatistic_addAtSite_zero hf hC v k
  have ht : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
  have h₀ : (fun u : ℝ => u - t) t = 0 := sub_self t
  simpa only [Function.comp_def, hUpdate, one_smul] using hd.scomp_of_eq t ht h₀.symm

end LevyProbe
