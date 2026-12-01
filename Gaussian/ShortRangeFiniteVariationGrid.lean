module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expected left-rectangle errors of bounded continuous finite-variation drifts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

namespace LevyProbe

/-- The local error of the left rectangle rule is bounded by the oscillation of the
integrand on the interval times the elapsed time. -/
theorem abs_shortRange_integral_sub_left_le {f : ℝ → ℝ} {s t C : ℝ} (hst : s ≤ t)
    (hf : IntervalIntegrable f volume s t)
    (hOsc : ∀ x ∈ Icc s t, |f x - f s| ≤ C) :
    |(∫ x in s..t, f x) - f s * (t-s)| ≤ C * (t-s) := by
  have hF : (∫ x in s..t, (f x - f s)) = (∫ x in s..t, f x) - f s * (t-s) := by
    rw [intervalIntegral.integral_sub hf intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_comm]
  rw [← hF]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f x - f s) (a := s) (b := t) (C := C) fun x hx => by
      rw [uIoc_of_le hst] at hx
      simpa only [Real.norm_eq_abs] using hOsc x ⟨hx.1.le, hx.2⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using h

/-- `universalityperturbation2`: bounded continuous drift paths have vanishing expected
absolute left-rectangle error on any fixed-interval deterministic mesh tending to zero. -/
theorem tendsto_integral_sum_shortRange_finiteVariationError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {a b M : ℝ} (hab : a ≤ b)
    (f : ℝ → Ω → ℝ) (hCont : ∀ᵐ ω ∂P, ContinuousOn (fun x => f x ω) (Icc a b))
    (hBound : ∀ᵐ ω ∂P, ∀ x ∈ Icc a b, |f x ω| ≤ M)
    (t : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hLeft : ∀ k, t k 0 = a) (hRight : ∀ k, t k (m k) = b)
    (hMesh : ∀ δ > 0, ∀ᶠ k in atTop, ∀ j < m k, t k (j+1) - t k j < δ)
    (hMeas : ∀ k j, j < m k → AEStronglyMeasurable (fun ω =>
      |(∫ x in t k j..t k (j+1), f x ω) - f (t k j) ω * (t k (j+1)-t k j)|) P) :
    Tendsto (fun k => ∫ ω, ∑ j ∈ Finset.range (m k),
      |(∫ x in t k j..t k (j+1), f x ω) - f (t k j) ω * (t k (j+1)-t k j)| ∂P)
      atTop (𝓝 0) := by
  let R (k j : ℕ) (ω : Ω) :=
    |(∫ x in t k j..t k (j+1), f x ω) - f (t k j) ω * (t k (j+1)-t k j)|
  have hGrid (k j : ℕ) (hj : j ≤ m k) : t k j ∈ Icc a b := by
    have h₁ := ht k (Nat.zero_le j)
    have h₂ := ht k hj
    exact ⟨hLeft k ▸ h₁, hRight k ▸ h₂⟩
  have hStep (k j : ℕ) : t k j ≤ t k (j+1) := ht k (Nat.le_succ j)
  have hSub (k j : ℕ) (hj : j < m k) : Icc (t k j) (t k (j+1)) ⊆ Icc a b :=
    Icc_subset_Icc (hGrid k j hj.le).1 (hGrid k (j+1) hj).2
  have hTotal (k : ℕ) : (∑ j ∈ Finset.range (m k), (t k (j+1) - t k j)) = b-a := by
    rw [Finset.sum_range_sub, hLeft k, hRight k]
  have hOne (k j : ℕ) (hj : j < m k) {ω : Ω} (hc : ContinuousOn (fun x => f x ω) (Icc a b))
      {C : ℝ} (hO : ∀ x ∈ Icc (t k j) (t k (j+1)), |f x ω - f (t k j) ω| ≤ C) :
      R k j ω ≤ C * (t k (j+1)-t k j) :=
    abs_shortRange_integral_sub_left_le (hStep k j)
      ((hc.mono (hSub k j hj)).intervalIntegrable_of_Icc (hStep k j)) hO
  have hZero : ∀ᵐ ω ∂P, Tendsto (fun k => ∑ j ∈ Finset.range (m k), R k j ω) atTop (𝓝 0) := by
    filter_upwards [hCont] with ω hc
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    let C := ε / (b-a+1)
    have hDen : 0 < b-a+1 := by linarith
    have hC : 0 < C := div_pos hε hDen
    have hFin : C * (b-a) < ε := by
      dsimp [C]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hDen]
      linarith only [hε]
    obtain ⟨δ, hδ, hO⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) C hC
    filter_upwards [hMesh δ hδ] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
    calc
      _ ≤ ∑ j ∈ Finset.range (m k), C * (t k (j+1)-t k j) := by
        refine Finset.sum_le_sum fun j hj => hOne k j (Finset.mem_range.mp hj) hc fun x hx => ?_
        have hj' := Finset.mem_range.mp hj
        have hDist : dist x (t k j) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          exact (sub_le_sub_right hx.2 _).trans_lt (hk j hj')
        have h := hO x (hSub k j hj' hx) (t k j) (hGrid k j hj'.le) hDist
        simpa only [Real.dist_eq] using h.le
      _ = C * (b-a) := by rw [← Finset.mul_sum, hTotal k]
      _ < ε := hFin
  have hLimits := tendsto_integral_of_dominated_convergence
    (fun _ : Ω => (2*M)*(b-a))
    (fun k => Finset.aestronglyMeasurable_fun_sum _ fun j hj => hMeas k j (Finset.mem_range.mp hj))
    (integrable_const _) (fun k => ?_) hZero
  · simpa only [integral_zero] using hLimits
  filter_upwards [hCont, hBound] with ω hc hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
  calc
    _ ≤ ∑ j ∈ Finset.range (m k), (2*M)*(t k (j+1)-t k j) := by
      refine Finset.sum_le_sum fun j hj => hOne k j (Finset.mem_range.mp hj) hc fun x hx => ?_
      have hj' := Finset.mem_range.mp hj
      have h := (abs_sub (f x ω) (f (t k j) ω)).trans
        (add_le_add (hω x (hSub k j hj' hx)) (hω (t k j) (hGrid k j hj'.le)))
      linarith only [h]
    _ = _ := by rw [← Finset.mul_sum, hTotal k]

end LevyProbe
