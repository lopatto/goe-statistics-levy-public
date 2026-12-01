module

public import Gaussian.TruncatedCauchyTimeContinuity
public import Gaussian.TruncatedCauchyDerivativeProfile
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Finite weighted smoothing by the continuum cutoff heat kernel. -/

@[expose] public section

noncomputable section

open ProbabilityTheory
open scoped NNReal BigOperators Nat

namespace LevyProbe

variable {ι : Type*}

/-- `universalityperturbation2`: the finite continuum smoothing of the
short-range kernel in LSY v4 (3.100), with the sampling factor in the weights. -/
def truncatedCauchyFiniteSmoothing (sites : Finset ι) (centers weights : ι → ℝ)
    (time density cutoff : ℝ≥0) (x : ℝ) : ℝ :=
  ∑ j ∈ sites, weights j * truncatedCauchyLebesgueDensity time density cutoff (x-centers j)

theorem truncatedCauchyFiniteSmoothing_nonneg (sites : Finset ι) (centers weights : ι → ℝ)
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density)
    (hCutoff : 0 < cutoff) (hWeights : ∀ j ∈ sites, 0 ≤ weights j) (x : ℝ) :
    0 ≤ truncatedCauchyFiniteSmoothing sites centers weights time density cutoff x := by
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (hWeights j hj) ((truncatedCauchyLebesgueDensity_spec hTime hDensity hCutoff).1 _)

theorem contDiff_truncatedCauchyFiniteSmoothing (sites : Finset ι) (centers weights : ι → ℝ)
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (truncatedCauchyFiniteSmoothing sites centers weights time density cutoff) := by
  let p := truncatedCauchyLebesgueDensity time density cutoff
  have hp : ContDiff ℝ (↑(⊤ : ℕ∞)) p := contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (hp.comp (contDiff_id.sub contDiff_const))

/-- Spatial differentiation of finite continuum smoothing commutes with the
sum over sites at every derivative order. -/
theorem iteratedDeriv_truncatedCauchyFiniteSmoothing (sites : Finset ι) (centers weights : ι → ℝ)
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (truncatedCauchyFiniteSmoothing sites centers weights time density cutoff) x =
      ∑ j ∈ sites, weights j * iteratedDeriv k
        (truncatedCauchyLebesgueDensity time density cutoff) (x-centers j) := by
  let p := truncatedCauchyLebesgueDensity time density cutoff
  have hp : ContDiff ℝ (↑(⊤ : ℕ∞)) p := contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff
  have hpK : ContDiff ℝ k p := hp.of_le (by simp)
  have hTerm (j : ι) : ContDiffAt ℝ k (fun y => weights j * p (y-centers j)) x :=
    (contDiff_const.mul (hpK.comp (contDiff_id.sub contDiff_const))).contDiffAt
  change iteratedDeriv k (fun y => ∑ j ∈ sites, weights j * p (y-centers j)) x = _
  rw [iteratedDeriv_fun_sum (fun j _ => hTerm j)]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [smul_eq_mul, iteratedDeriv_comp_sub_const] using
    (iteratedDeriv_fun_const_smul_field (n := k) (x := x) (weights j) (fun y => p (y-centers j)))

/-- Time differentiation of finite continuum smoothing commutes with the sum
of the cutoff generators at the shifted sites. -/
theorem hasDerivAt_time_truncatedCauchyFiniteSmoothing (sites : Finset ι) (centers weights : ι → ℝ)
    {time : ℝ} {density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density)
    (hCutoff : 0 < cutoff) (x : ℝ) :
    HasDerivAt (fun t : ℝ => truncatedCauchyFiniteSmoothing sites centers weights
      (Real.toNNReal t) density cutoff x)
      (∑ j ∈ sites, weights j * truncatedCauchySymmetricGenerator density cutoff
        (truncatedCauchyLebesgueDensity (Real.toNNReal time) density cutoff) (x-centers j)) time := by
  apply HasDerivAt.fun_sum
  intro j _
  exact (hasDerivAt_truncatedCauchyLebesgueDensity hTime hDensity hCutoff (x-centers j)).const_mul _

private theorem abs_sum_weighted_le (sites : Finset ι) (weights values bound : ι → ℝ)
    (hBound : ∀ j ∈ sites, |values j| ≤ bound j) :
    |∑ j ∈ sites, weights j * values j| ≤ ∑ j ∈ sites, |weights j| * bound j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hBound j hj) (abs_nonneg _)

/-- Pointwise estimates of derivatives of the cutoff density give the
corresponding weighted estimate of the continuum smoothing. -/
theorem abs_iteratedDeriv_truncatedCauchyFiniteSmoothing_le (sites : Finset ι)
    (centers weights bound : ι → ℝ) {time density cutoff : ℝ≥0} (hTime : 0 < time)
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (k : ℕ) (x : ℝ)
    (hBound : ∀ j ∈ sites, |iteratedDeriv k
      (truncatedCauchyLebesgueDensity time density cutoff) (x-centers j)| ≤ bound j) :
    |iteratedDeriv k (truncatedCauchyFiniteSmoothing sites centers weights time density cutoff) x| ≤
      ∑ j ∈ sites, |weights j| * bound j := by
  rw [iteratedDeriv_truncatedCauchyFiniteSmoothing sites centers weights hTime hDensity hCutoff]
  exact abs_sum_weighted_le sites weights _ bound hBound

/-- `universalityperturbation2`: the full Cauchy smoothing controls the
derivatives of the cutoff smoothing, in the form used for LSY v4 (3.116). -/
theorem abs_iteratedDeriv_truncatedCauchyFiniteSmoothing_le_cauchy (sites : Finset ι)
    (centers weights : ι → ℝ) {time density cutoff : ℝ≥0} (hTime : 0 < time)
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (k : ℕ) (x : ℝ) :
    let γ := Real.toNNReal (Real.pi*(density : ℝ)*(time : ℝ))
    let u := 2*(time : ℝ)*(density : ℝ)/(cutoff : ℝ)
    |iteratedDeriv k (truncatedCauchyFiniteSmoothing sites centers weights time density cutoff) x| ≤
      (3*Real.exp (u*(Real.pi+1))*((k.factorial : ℝ)/(γ : ℝ)^k)) *
        ∑ j ∈ sites, |weights j| * cauchyPDFReal 0 γ (x-centers j) := by
  let γ := Real.toNNReal (Real.pi*(density : ℝ)*(time : ℝ))
  let u := 2*(time : ℝ)*(density : ℝ)/(cutoff : ℝ)
  let A := 3*Real.exp (u*(Real.pi+1))*((k.factorial : ℝ)/(γ : ℝ)^k)
  change _ ≤ A * ∑ j ∈ sites, |weights j| * cauchyPDFReal 0 γ (x-centers j)
  refine (abs_iteratedDeriv_truncatedCauchyFiniteSmoothing_le sites centers weights
    (fun j => A * cauchyPDFReal 0 γ (x-centers j)) hTime hDensity hCutoff k x ?_).trans_eq ?_
  · exact fun j _ => abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le hTime hDensity hCutoff k _
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- `universalityperturbation2`: the time derivative of the continuum
smoothing is controlled by the weighted quadratic profile at each site. -/
theorem abs_deriv_time_truncatedCauchyFiniteSmoothing_le (sites : Finset ι)
    (centers weights : ι → ℝ) {time density cutoff : ℝ≥0} (hTime : 0 < time)
    (hDensity : 0 < density) (hTimeCutoff : time ≤ cutoff) (x : ℝ) :
    |deriv (fun t : ℝ => truncatedCauchyFiniteSmoothing sites centers weights
      (Real.toNNReal t) density cutoff x) time| ≤
      ∑ j ∈ sites, |weights j| * (truncatedCauchyTimeDerivativeConstant density /
        ((x-centers j)^2+(Real.pi*(density : ℝ)*(time : ℝ))^2)) := by
  have hTime' : 0 < (time : ℝ) := hTime
  have hCutoff : 0 < cutoff := hTime.trans_le hTimeCutoff
  have hDeriv := hasDerivAt_time_truncatedCauchyFiniteSmoothing sites centers weights hTime' hDensity hCutoff x
  rw [hDeriv.deriv, Real.toNNReal_coe]
  apply abs_sum_weighted_le
  intro j _
  have hExact := hasDerivAt_truncatedCauchyLebesgueDensity hTime' hDensity hCutoff (x-centers j)
  have hProfile := abs_deriv_time_truncatedCauchyLebesgueDensity_le_of_le_cutoff
    hTime hDensity hTimeCutoff (x-centers j)
  rwa [hExact.deriv, Real.toNNReal_coe] at hProfile

/-- `universalityperturbation2`: quantitative time continuity of the finite
continuum smoothing through the cutoff-time window. -/
theorem abs_sub_truncatedCauchyFiniteSmoothing_le_time (sites : Finset ι)
    (centers weights : ι → ℝ) {s t density cutoff : ℝ≥0} (hs : 0 < s)
    (hDensity : 0 < density) (hst : s ≤ t) (htCutoff : t ≤ cutoff) (x : ℝ) :
    |truncatedCauchyFiniteSmoothing sites centers weights t density cutoff x -
      truncatedCauchyFiniteSmoothing sites centers weights s density cutoff x| ≤
      ∑ j ∈ sites, |weights j| * (truncatedCauchyTimeDerivativeConstant density * ((t : ℝ)-(s : ℝ)) /
        ((x-centers j)^2+(Real.pi*(density : ℝ)*(s : ℝ))^2)) := by
  simp only [truncatedCauchyFiniteSmoothing, ← Finset.sum_sub_distrib, ← mul_sub]
  exact abs_sum_weighted_le sites weights _ _ (fun j _ =>
    abs_sub_truncatedCauchyLebesgueDensity_le_time hs hDensity hst htCutoff (x-centers j))

end LevyProbe
