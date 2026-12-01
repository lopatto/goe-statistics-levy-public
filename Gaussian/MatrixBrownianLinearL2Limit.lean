module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.MetricSpace.Cauchy

/-! Taking mean-square limits of real Brownian trace sums from a uniform refinement bound. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace LevyProbe

/-- The squared norm of a real `L²` class is the integral of the squared representative. -/
theorem norm_toLp_two_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) : ‖hf.toLp f‖^2 = ∫ ω, (f ω)^2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- A uniform bound on squared refinement errors that tends to zero gives a genuine
limit in real `L²`. The bound may depend only on the coarser index. -/
theorem exists_tendsto_toLp_two_of_tail_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ} (hF : ∀ k, MemLp (F k) 2 P) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hBound : ∀ k d : ℕ, (∫ ω, (F k ω - F (k+d) ω)^2 ∂P) ≤ e k) :
    ∃ Y : Lp ℝ 2 P, Tendsto (fun k => (hF k).toLp (F k)) atTop (𝓝 Y) := by
  let S (k : ℕ) := (hF k).toLp (F k)
  have hSq (k l : ℕ) : dist (S k) (S l)^2 = ∫ ω, (F k ω - F l ω)^2 ∂P := by
    rw [dist_eq_norm]
    change ‖(hF k).toLp (F k) - (hF l).toLp (F l)‖^2 = _
    rw [← (hF k).toLp_sub (hF l), norm_toLp_two_sq_eq_integral]
    rfl
  have hRoot : Tendsto (fun k => Real.sqrt (e k)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      ((Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto.comp he)
  have hDist (k l : ℕ) (hkl : k ≤ l) : dist (S k) (S l) ≤ Real.sqrt (e k) := by
    apply Real.le_sqrt_of_sq_le
    rw [hSq]
    simpa only [Nat.add_sub_cancel' hkl] using hBound k (l-k)
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ hDist hRoot)

end LevyProbe
