module

public import Gaussian.ShortRangeComparisonPaths
public import Gaussian.TruncatedCauchySmoothingTaylor
import Gaussian.TruncatedCauchyFiniteSmoothingPDE

/-! The continuum cutoff profile used in the stochastic comparison energy. -/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal Topology

namespace LevyProbe

variable {Ω ι : Type*}

/-- A finite weighted cutoff heat profile is evaluated at age `t-s₁+s₀`
on the comparison window. A positive floor extends all fields measurably
across times outside that window. The weights include the mesh normalization. -/
def truncatedCauchyComparisonMixedPartial (sites : Finset ι) (centers : ι → ℝ) (weights : Ω → ι → ℝ)
    (density cutoff : ℝ≥0) (lower s₀ s₁ : ℝ) (m k : ℕ) (t : ℝ) (ω : Ω) (x : ℝ) : ℝ :=
  truncatedCauchyFiniteSmoothingMixedPartial sites centers (weights ω) density cutoff m k
    (max (lower/2) (t-s₁+s₀)) x

/-- The value, time derivative, and first two spatial derivatives of the
concrete comparison profile in LSY (3.100) and (3.121). -/
def truncatedCauchyComparisonProfile (sites : Finset ι) (centers : ι → ℝ) (weights : Ω → ι → ℝ)
    (density cutoff : ℝ≥0) (lower s₀ s₁ : ℝ) : ShortRangeComparisonProfile Ω where
  value := truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ 0 0
  timeDeriv := truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ 1 0
  grad := truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ 0 1
  hess := truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ 0 2

theorem truncatedCauchyComparisonMixedPartial_eq_of_lower_le (sites : Finset ι)
    (centers : ι → ℝ) (weights : Ω → ι → ℝ) (density cutoff : ℝ≥0) {lower s₀ s₁ t : ℝ}
    (hLower : 0 ≤ lower) (hAge : lower ≤ t-s₁+s₀) (m k : ℕ) (ω : Ω) (x : ℝ) :
    truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ m k t ω x =
      truncatedCauchyFiniteSmoothingMixedPartial sites centers (weights ω) density cutoff m k (t-s₁+s₀) x := by
  unfold truncatedCauchyComparisonMixedPartial
  rw [max_eq_right ((half_le_self hLower).trans hAge)]

theorem continuous_truncatedCauchyComparisonMixedPartial (sites : Finset ι)
    (centers : ι → ℝ) (weights : Ω → ι → ℝ) {density cutoff : ℝ≥0} {lower s₀ s₁ : ℝ}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (hLower : 0 < lower) (m k : ℕ) (ω : Ω) :
    Continuous (fun p : ℝ × ℝ => truncatedCauchyComparisonMixedPartial sites centers weights
      density cutoff lower s₀ s₁ m k p.1 ω p.2) := by
  let shift (p : ℝ × ℝ) := (max (lower/2) (p.1-s₁+s₀),p.2)
  have hShift : Continuous shift := by unfold shift; fun_prop
  rw [← continuousOn_univ]
  exact (continuousOn_truncatedCauchyFiniteSmoothingMixedPartial sites centers (weights ω)
    hDensity hCutoff m k).comp hShift.continuousOn
      (fun p _ => (half_pos hLower).trans_le (le_max_left (lower/2) (p.1-s₁+s₀)))

theorem measurable_truncatedCauchyComparisonMixedPartial [MeasurableSpace Ω] (sites : Finset ι)
    (centers : ι → ℝ) (weights : Ω → ι → ℝ) (hWeights : ∀ j ∈ sites, Measurable (fun ω => weights ω j))
    {density cutoff : ℝ≥0} {lower s₀ s₁ : ℝ} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hLower : 0 < lower) (m k : ℕ) :
    Measurable (fun p : ℝ × Ω × ℝ => truncatedCauchyComparisonMixedPartial sites centers weights
      density cutoff lower s₀ s₁ m k p.1 p.2.1 p.2.2) := by
  unfold truncatedCauchyComparisonMixedPartial truncatedCauchyFiniteSmoothingMixedPartial
  apply Finset.measurable_sum
  intro j hj
  let shift (p : ℝ×ℝ) := (max (lower/2) (p.1-s₁+s₀),p.2-centers j)
  have hShift : Continuous shift := by unfold shift; fun_prop
  have hKernel : Continuous (fun p : ℝ×ℝ =>
      truncatedCauchyMixedPartial density cutoff m k (shift p).1 (shift p).2) := by
    rw [← continuousOn_univ]
    exact (continuousOn_truncatedCauchyMixedPartial hDensity hCutoff m k).comp hShift.continuousOn
      (fun p _ => (half_pos hLower).trans_le (le_max_left (lower/2) (p.1-s₁+s₀)))
  have hProj : Measurable (fun p : ℝ × Ω × ℝ => (p.1,p.2.2)) := measurable_fst.prodMk measurable_snd.snd
  exact ((hWeights j hj).comp measurable_snd.fst).mul (hKernel.measurable.comp hProj)

theorem hasDerivAt_time_truncatedCauchyComparisonMixedPartial (sites : Finset ι)
    (centers : ι → ℝ) (weights : Ω → ι → ℝ) {density cutoff : ℝ≥0} {lower s₀ s₁ t : ℝ}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (hLower : 0 < lower)
    (hAge : lower ≤ t-s₁+s₀) (m k : ℕ) (ω : Ω) (x : ℝ) :
    HasDerivAt (fun r => truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ m k r ω x)
      (truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ (m+1) k t ω x) t := by
  let age (r : ℝ) := r-s₁+s₀
  have hClock : HasDerivAt age 1 t := ((hasDerivAt_id t).sub_const s₁).add_const s₀
  have hNearAt : lower/2 < age t := (half_lt_self hLower).trans_le hAge
  have hAgePos : 0 < age t := hLower.trans_le hAge
  have hEq : (fun r => truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ m k r ω x)
      =ᶠ[𝓝 t] (fun r => truncatedCauchyFiniteSmoothingMixedPartial sites centers (weights ω) density cutoff m k (age r) x) := by
    have hNear : ∀ᶠ r in 𝓝 t, lower/2 < age r := hClock.continuousAt (Ioi_mem_nhds hNearAt)
    filter_upwards [hNear] with r hr
    unfold truncatedCauchyComparisonMixedPartial
    rw [max_eq_right hr.le]
  have hRaw := (hasDerivAt_time_truncatedCauchyFiniteSmoothingMixedPartial sites centers (weights ω)
    hAgePos hDensity hCutoff m k x).comp t hClock
  rw [truncatedCauchyComparisonMixedPartial_eq_of_lower_le sites centers weights density cutoff hLower.le hAge]
  have hRaw' : HasDerivAt
      (fun r => truncatedCauchyFiniteSmoothingMixedPartial sites centers (weights ω) density cutoff m k (age r) x)
      (truncatedCauchyFiniteSmoothingMixedPartial sites centers (weights ω) density cutoff (m+1) k (age t) x) t := by
    simpa only [Function.comp_def,mul_one] using hRaw
  exact hRaw'.congr_of_eventuallyEq hEq

theorem hasDerivAt_space_truncatedCauchyComparisonMixedPartial (sites : Finset ι)
    (centers : ι → ℝ) (weights : Ω → ι → ℝ) {density cutoff : ℝ≥0} {lower s₀ s₁ : ℝ}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (hLower : 0 < lower) (m k : ℕ) (t : ℝ) (ω : Ω) (x : ℝ) :
    HasDerivAt (truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ m k t ω)
      (truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ m (k+1) t ω x) x :=
  hasDerivAt_space_truncatedCauchyFiniteSmoothingMixedPartial sites centers (weights ω)
    ((half_pos hLower).trans_le (le_max_left _ _)) hDensity hCutoff m k x

/-- On its active time interval the comparison value is the actual finite
weighted Cauchy convolution from (3.100). -/
theorem truncatedCauchyComparisonProfile_value_eq (sites : Finset ι)
    (centers : ι → ℝ) (weights : Ω → ι → ℝ) (density cutoff : ℝ≥0) {lower s₀ s₁ t : ℝ}
    (hLower : 0 ≤ lower) (hAge : lower ≤ t-s₁+s₀) (ω : Ω) :
    (truncatedCauchyComparisonProfile sites centers weights density cutoff lower s₀ s₁).value t ω =
      truncatedCauchyFiniteSmoothing sites centers (weights ω) (Real.toNNReal (t-s₁+s₀)) density cutoff := by
  funext x
  exact (truncatedCauchyComparisonMixedPartial_eq_of_lower_le sites centers weights density cutoff
    hLower hAge 0 0 ω x).trans
      (truncatedCauchyFiniteSmoothingMixedPartial_zero_zero sites centers (weights ω) density cutoff _ x)

/-- The time coefficient of the concrete profile is its paired cutoff
generator at every time in the active comparison window. -/
theorem truncatedCauchyComparisonProfile_timeDeriv_eq_generator (sites : Finset ι)
    (centers : ι → ℝ) (weights : Ω → ι → ℝ) {density cutoff : ℝ≥0} {lower s₀ s₁ t : ℝ}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (hLower : 0 < lower)
    (hAge : lower ≤ t-s₁+s₀) (ω : Ω) (x : ℝ) :
    let f := truncatedCauchyComparisonProfile sites centers weights density cutoff lower s₀ s₁
    f.timeDeriv t ω x = truncatedCauchySymmetricGenerator density cutoff (f.value t ω) x := by
  let age := t-s₁+s₀
  have hAge₀ : 0 < age := hLower.trans_le hAge
  have hTime := hasDerivAt_time_truncatedCauchyFiniteSmoothingMixedPartial sites centers (weights ω)
    hAge₀ hDensity hCutoff 0 0 x
  have hGen := hasDerivAt_shifted_time_truncatedCauchyFiniteSmoothing sites centers (weights ω)
    (time := age) (offset := 0) (by simpa only [add_zero] using hAge₀) hDensity hCutoff x
  simp only [add_zero] at hGen
  simp only [truncatedCauchyFiniteSmoothingMixedPartial_zero_zero,Nat.zero_add] at hTime
  change truncatedCauchyComparisonMixedPartial sites centers weights density cutoff lower s₀ s₁ 1 0 t ω x = _
  rw [truncatedCauchyComparisonMixedPartial_eq_of_lower_le sites centers weights density cutoff hLower.le hAge,
    truncatedCauchyComparisonProfile_value_eq sites centers weights density cutoff hLower.le hAge]
  exact hTime.unique hGen

end LevyProbe
