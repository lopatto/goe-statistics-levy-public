module

public import Gaussian.TruncatedCauchyFiniteSmoothing
public import Gaussian.TruncatedCauchyJointRegularity
import Gaussian.TimeSpaceTaylor

/-! Joint regularity and the mesh Taylor bound for finite cutoff smoothing. -/

@[expose] public section

noncomputable section

open scoped NNReal BigOperators

namespace LevyProbe

variable {ι : Type*}

/-- The mixed derivatives of finite weighted continuum smoothing. -/
def truncatedCauchyFiniteSmoothingMixedPartial (sites : Finset ι) (centers weights : ι → ℝ)
    (density cutoff : ℝ≥0) (m k : ℕ) (time x : ℝ) : ℝ :=
  ∑ j ∈ sites, weights j * truncatedCauchyMixedPartial density cutoff m k time (x-centers j)

@[simp] theorem truncatedCauchyFiniteSmoothingMixedPartial_zero_zero (sites : Finset ι)
    (centers weights : ι → ℝ) (density cutoff : ℝ≥0) (time x : ℝ) :
    truncatedCauchyFiniteSmoothingMixedPartial sites centers weights density cutoff 0 0 time x =
      truncatedCauchyFiniteSmoothing sites centers weights (Real.toNNReal time) density cutoff x := by
  simp only [truncatedCauchyFiniteSmoothingMixedPartial, truncatedCauchyMixedPartial_zero_time,
    iteratedDeriv_zero, truncatedCauchyFiniteSmoothing]

theorem hasDerivAt_time_truncatedCauchyFiniteSmoothingMixedPartial (sites : Finset ι)
    (centers weights : ι → ℝ) {time : ℝ} {density cutoff : ℝ≥0} (hTime : 0 < time)
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (m k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => truncatedCauchyFiniteSmoothingMixedPartial sites centers weights
      density cutoff m k t x)
      (truncatedCauchyFiniteSmoothingMixedPartial sites centers weights density cutoff (m+1) k time x) time := by
  apply HasDerivAt.fun_sum
  intro j _
  exact (hasDerivAt_time_truncatedCauchyMixedPartial hTime hDensity hCutoff m k (x-centers j)).const_mul _

theorem hasDerivAt_space_truncatedCauchyFiniteSmoothingMixedPartial (sites : Finset ι)
    (centers weights : ι → ℝ) {time : ℝ} {density cutoff : ℝ≥0} (hTime : 0 < time)
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (m k : ℕ) (x : ℝ) :
    HasDerivAt (truncatedCauchyFiniteSmoothingMixedPartial sites centers weights density cutoff m k time)
      (truncatedCauchyFiniteSmoothingMixedPartial sites centers weights density cutoff m (k+1) time x) x := by
  apply HasDerivAt.fun_sum
  intro j _
  have h := hasDerivAt_space_truncatedCauchyMixedPartial hTime hDensity hCutoff m k (x-centers j)
  have hShift := h.comp x ((hasDerivAt_id x).sub_const (centers j))
  simpa only [Function.comp_def, id_eq, mul_one] using hShift.const_mul (weights j)

/-- `universalityperturbation2`: the finite continuum smoothing has jointly
continuous mixed derivatives on positive times, as required in LSY v4 (3.121). -/
theorem continuousOn_truncatedCauchyFiniteSmoothingMixedPartial (sites : Finset ι)
    (centers weights : ι → ℝ) {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (m k : ℕ) : ContinuousOn (fun a : ℝ×ℝ => truncatedCauchyFiniteSmoothingMixedPartial
      sites centers weights density cutoff m k a.1 a.2) {a : ℝ×ℝ | 0 < a.1} := by
  apply continuousOn_finsetSum
  intro j _
  let shift (a : ℝ×ℝ) := (a.1, a.2-centers j)
  have hShift : Continuous shift := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have h := (continuousOn_truncatedCauchyMixedPartial hDensity hCutoff m k).comp
    hShift.continuousOn (show Set.MapsTo shift {a : ℝ×ℝ | 0 < a.1} {a : ℝ×ℝ | 0 < a.1} from fun _ h => h)
  exact continuousOn_const.mul h

private theorem exists_abs_truncatedCauchyFiniteSmoothingMixedPartial_le (sites : Finset ι)
    (centers weights : ι → ℝ) {lower : ℝ} {density cutoff : ℝ≥0} (hLower : 0 < lower)
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) (m k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t x : ℝ, lower ≤ t →
      |truncatedCauchyFiniteSmoothingMixedPartial sites centers weights density cutoff m k t x| ≤ M := by
  obtain ⟨B, hB, hUnif⟩ := exists_abs_truncatedCauchyMixedPartial_le hLower hDensity hCutoff m k
  refine ⟨∑ j ∈ sites, |weights j| * B, Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) hB), ?_⟩
  intro t x ht
  unfold truncatedCauchyFiniteSmoothingMixedPartial
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hUnif t (x-centers j) ht) (abs_nonneg _)

/-- `universalityperturbation2`: on every positive-time interval the smooth
continuum approximation in LSY v4 (3.121) has a uniform mesh increment bound.
The spatial quadratic term is evaluated at the old time and old position. -/
theorem exists_truncatedCauchyFiniteSmoothing_timeSpaceTaylor_bound (sites : Finset ι)
    (centers weights : ι → ℝ) {lower : ℝ} {density cutoff : ℝ≥0} (hLower : 0 < lower)
    (hDensity : 0 < density) (hCutoff : 0 < cutoff) :
    let f (t : ℝ) := truncatedCauchyFiniteSmoothing sites centers weights (Real.toNNReal t) density cutoff
    ∃ Mtt Mtx Mxxx : ℝ, 0 ≤ Mtt ∧ 0 ≤ Mtx ∧ 0 ≤ Mxxx ∧
      ∀ t T x y : ℝ, lower ≤ t → t ≤ T →
        |f T y - f t x - deriv (fun s => f s x) t*(T-t) - deriv (f t) x*(y-x) -
          deriv (deriv (f t)) x*(y-x)^2/2| ≤
            Mtt*(T-t)^2 + Mtx*(T-t)*|y-x| + Mxxx*|y-x|^3/6 := by
  let F := truncatedCauchyFiniteSmoothingMixedPartial sites centers weights density cutoff
  let f (t : ℝ) := truncatedCauchyFiniteSmoothing sites centers weights (Real.toNNReal t) density cutoff
  have hf (t x : ℝ) : F 0 0 t x = f t x :=
    truncatedCauchyFiniteSmoothingMixedPartial_zero_zero sites centers weights density cutoff t x
  obtain ⟨Mtt, hMtt, hTT⟩ := exists_abs_truncatedCauchyFiniteSmoothingMixedPartial_le
    sites centers weights hLower hDensity hCutoff 2 0
  obtain ⟨Mtx, hMtx, hTX⟩ := exists_abs_truncatedCauchyFiniteSmoothingMixedPartial_le
    sites centers weights hLower hDensity hCutoff 1 1
  obtain ⟨Mxxx, hMxxx, hXXX⟩ := exists_abs_truncatedCauchyFiniteSmoothingMixedPartial_le
    sites centers weights hLower hDensity hCutoff 0 3
  refine ⟨Mtt, Mtx, Mxxx, hMtt, hMtx, hMxxx, ?_⟩
  intro t T x y hLowerTime htT
  have ht : 0 < t := hLower.trans_le hLowerTime
  have htNN : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
  have hTime₀ {r : ℝ} (hr : 0 < r) (z : ℝ) : HasDerivAt (fun s => f s z) (F 1 0 r z) r := by
    change HasDerivAt (fun s => f s z) (F (0+1) 0 r z) r
    rw [show (fun s => f s z) = (fun s => F 0 0 s z) from funext (fun s => (hf s z).symm)]
    exact hasDerivAt_time_truncatedCauchyFiniteSmoothingMixedPartial sites centers weights hr hDensity hCutoff 0 0 z
  have hSpace (z : ℝ) : iteratedDeriv 3 (f t) z = F 0 3 t z := by
    rw [show f t = truncatedCauchyFiniteSmoothing sites centers weights (Real.toNNReal t) density cutoff from rfl,
      iteratedDeriv_truncatedCauchyFiniteSmoothing sites centers weights htNN hDensity hCutoff]
    simp only [F, truncatedCauchyFiniteSmoothingMixedPartial, truncatedCauchyMixedPartial_zero_time]
  have h := abs_time_space_taylorRemainder_le (f := f) (ft := F 1 0) (ftt := F 2 0) (ftx := F 1 1)
    (t := t) (T := T) (x := x) (y := y) (Mtt := Mtt) (Mtx := Mtx) (Mxxx := Mxxx) htT
    (fun s hs => hTime₀ (ht.trans_le hs.1) y)
    (fun s hs => hasDerivAt_time_truncatedCauchyFiniteSmoothingMixedPartial sites centers weights
      (ht.trans_le hs.1) hDensity hCutoff 1 0 y)
    (fun z _ => hasDerivAt_space_truncatedCauchyFiniteSmoothingMixedPartial sites centers weights
      ht hDensity hCutoff 1 0 z)
    ((contDiff_truncatedCauchyFiniteSmoothing sites centers weights htNN hDensity hCutoff).of_le (by simp))
    (fun s hs => hTT s y (hLowerTime.trans hs.1)) (fun z _ => hTX t z hLowerTime)
    (fun z _ => (hSpace z).symm ▸ hXXX t z hLowerTime)
  change |f T y-f t x-deriv (fun s => f s x) t*(T-t)-deriv (f t) x*(y-x)-
    deriv (deriv (f t)) x*(y-x)^2/2| ≤ _
  rw [(hTime₀ ht x).deriv]
  exact h

end LevyProbe
