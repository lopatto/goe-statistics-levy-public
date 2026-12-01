module

public import Gaussian.DysonClusterRemainderExpectation
import Mathlib.Topology.Instances.Real.Lemmas

/-! Summing the expected cluster Taylor errors over a vanishing mesh also vanishes. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace LevyProbe

/-- Summing the order-three-half bounds gives a factor of the square root of
mesh width times the total interval length. -/
theorem tendsto_integral_abs_sum_dysonClusterRemainder
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b C : ℝ} (hC : 0 ≤ C)
    (t : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hLeft : ∀ k, t k 0 = a) (hRight : ∀ k, t k (m k) = b)
    (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0))
    (hMesh : ∀ k j, j < m k → t k (j+1)-t k j ≤ μ k)
    (e : ℕ → ℕ → Ω → ℝ)
    (hCell : ∀ᶠ k in atTop, ∀ j < m k,
      (∫ w, |e k j w| ∂P) ≤ C*(Real.sqrt (t k (j+1)-t k j))^3) :
    Tendsto (fun k => ∑ j ∈ Finset.range (m k), ∫ w, |e k j w| ∂P) atTop (𝓝 0) := by
  have hLo (k : ℕ) : 0 ≤ ∑ j ∈ Finset.range (m k), ∫ w, |e k j w| ∂P :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun w => abs_nonneg _
  have hUp : ∀ᶠ k in atTop, (∑ j ∈ Finset.range (m k), ∫ w, |e k j w| ∂P) ≤
      C*Real.sqrt (μ k)*(b-a) := by
    filter_upwards [hCell] with k hk
    calc
      _ ≤ ∑ j ∈ Finset.range (m k), C*Real.sqrt (μ k)*(t k (j+1)-t k j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        let h := t k (j+1)-t k j
        have h₀ : 0 ≤ h := sub_nonneg.mpr (ht k (Nat.le_succ j))
        have hs : Real.sqrt h ≤ Real.sqrt (μ k) := Real.sqrt_le_sqrt (hMesh k j hj')
        have hEq : (Real.sqrt h)^3 = Real.sqrt h*h := by rw [pow_succ',Real.sq_sqrt h₀]
        exact (hk j hj').trans (by
          change C*(Real.sqrt h)^3 ≤ _
          rw [hEq,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC) h₀)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (t k) (m k), hLeft k, hRight k]
  have hSqrt : Tendsto (fun k => Real.sqrt (μ k)) atTop (𝓝 0) := by
    have h : Tendsto (Real.sqrt ∘ μ) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hμ
    simpa only [Function.comp_def,Real.sqrt_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall hLo) hUp
  simpa only [mul_zero,zero_mul] using (hSqrt.const_mul C).mul_const (b-a)

end LevyProbe
