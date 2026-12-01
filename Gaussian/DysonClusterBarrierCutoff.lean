module

public import Gaussian.DysonClusterRadiusClip
public import Gaussian.DysonClusterLogSqrt
public import Gaussian.ShortRangeExpWeightBounds

/-! A smooth bounded collision test with an upper bound independent of the lower cutoff. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace LevyProbe

/-- The true radial derivatives agree on the whole safe interval. The test
remains below the lower-boundary value after crossing that boundary. -/
theorem exists_dysonCluster_boundedBarrier {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 3 f ∧ Monotone f ∧
      (∀ r, f r ≤ dysonClusterLogSqrt c (2*b)) ∧
      (∀ r ≤ a, f r ≤ dysonClusterLogSqrt c a) ∧
      (∀ r ∈ Icc a b, f r = dysonClusterLogSqrt c r ∧
        deriv f r = 1/r+c/(2*Real.sqrt r) ∧
        deriv (deriv f) r = -1/r^2-c/(4*r*Real.sqrt r)) ∧
      ∃ M, 0 ≤ M ∧ (∀ r, |f r| ≤ M) ∧ (∀ r, |deriv f r| ≤ M) ∧
        (∀ r, |deriv (deriv f) r| ≤ M) ∧ (∀ r, |iteratedDeriv 3 f r| ≤ M) := by
  obtain ⟨φ,hφ,hMono,hBound,hCore,hL,hR⟩ := exists_dysonCluster_radiusClip ha hab
  let f (r : ℝ) := dysonClusterLogSqrt c (φ r)
  have hPos (r : ℝ) : 0 < φ r := (by positivity : 0 < a/4).trans_le (hBound r).1
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    have hLog := (Real.contDiffAt_log.mpr (hPos r).ne' : ContDiffAt ℝ ∞ Real.log (φ r))
    have hSqrt := Real.contDiffAt_sqrt (n := ∞) (hPos r).ne'
    exact (hLog.comp r hφ.contDiffAt).add (contDiffAt_const.mul (hSqrt.comp r hφ.contDiffAt))
  have hfMono : Monotone f := fun r s h => dysonClusterLogSqrt_le hc (hPos r) (hMono h)
  have hfUp (r : ℝ) : f r ≤ dysonClusterLogSqrt c (2*b) :=
    dysonClusterLogSqrt_le hc (hPos r) (hBound r).2
  have hEq {r : ℝ} (hr : r ∈ Icc a b) : f =ᶠ[𝓝 r] dysonClusterLogSqrt c := by
    have hInner : r ∈ Ioo (a/2) (b+a/2) := by constructor <;> linarith only [ha,hr.1,hr.2]
    filter_upwards [Ioo_mem_nhds hInner.1 hInner.2] with t ht
    unfold f
    rw [hCore ht]
    rfl
  have hfLo (r : ℝ) (hr : r ≤ a) : f r ≤ dysonClusterLogSqrt c a :=
    (hfMono hr).trans_eq (hEq ⟨le_rfl,hab⟩).eq_of_nhds
  have hLeft (r : ℝ) (hr : r ≤ 0) : f r = dysonClusterLogSqrt c (a/4) := by simp only [f,hL r hr]
  have hRight (r : ℝ) (hr : r ≥ b+a) : f r = dysonClusterLogSqrt c (b+3*a/4) := by simp only [f,hR r hr]
  obtain ⟨hf₃,M,hM,_,hM₀,hM₁,hM₂,hM₃⟩ := exists_shortRange_taylor_bound hf hLeft hRight 0
  refine ⟨f,hf₃,hfMono,hfUp,hfLo,?_,M,zero_le_one.trans hM,hM₀,hM₁,hM₂,hM₃⟩
  intro r hr
  have h := hEq hr
  have hr₀ := ha.trans_le hr.1
  exact ⟨h.eq_of_nhds,h.deriv_eq.trans (deriv_dysonClusterLogSqrt c hr₀),
    h.deriv.deriv_eq.trans (deriv_deriv_dysonClusterLogSqrt c hr₀)⟩

end LevyProbe
