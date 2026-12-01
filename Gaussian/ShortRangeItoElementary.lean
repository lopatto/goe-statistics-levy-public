module

public import TauCeti.Probability.BrownianMotion.Filtered
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Predictable linear and centered quadratic terms in the short-range energy expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators NNReal

namespace LevyProbe

/-- On a deterministic grid the first two Brownian Taylor terms with predictable left
heights have mean zero after the variance is removed from the second term. A sampled
stop enters through multiplying both heights by its left-endpoint indicator. -/
theorem integral_sum_shortRange_centeredTaylor_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (m : ℕ) (A H : ℕ → Ω → ℝ)
    (hA : ∀ j < m, Measurable[ℱ (t j)] (A j)) (hAm : ∀ j < m, MemLp (A j) 2 P)
    (hH : ∀ j < m, Measurable[ℱ (t j)] (H j)) (hHm : ∀ j < m, MemLp (H j) 2 P) :
    (∫ ω, ∑ j ∈ Finset.range m, (A j ω * (B (t (j+1)) ω - B (t j) ω) +
        H j ω * ((B (t (j+1)) ω - B (t j) ω)^2 - ((t (j+1) : ℝ) - t j))) ∂P) = 0 := by
  let _ : IsProbabilityMeasure P := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let Δ (j : ℕ) (ω : Ω) := B (t (j+1)) ω - B (t j) ω
  let d (j : ℕ) := (t (j+1) : ℝ) - t j
  change (∫ ω, ∑ j ∈ Finset.range m, (A j ω * Δ j ω + H j ω * ((Δ j ω)^2 - d j)) ∂P) = 0
  have hOneA (j : ℕ) (hj : j < m) : Integrable (fun ω => A j ω * Δ j ω) P :=
    (hB.memLp_mul_sub (ht (Nat.le_succ j)) (hA j hj).stronglyMeasurable (hAm j hj)).integrable
      (by norm_num)
  have hOneH (j : ℕ) (hj : j < m) : Integrable (fun ω => H j ω * ((Δ j ω)^2 - d j)) P :=
    (hB.memLp_mul_sq_sub_sub (ht (Nat.le_succ j)) (hH j hj) (hHm j hj)).integrable (by norm_num)
  have hBoth (j : ℕ) (hj : j < m) :
      Integrable (fun ω => A j ω * Δ j ω + H j ω * ((Δ j ω)^2 - d j)) P :=
    (hOneA j hj).add (hOneH j hj)
  rw [integral_finsetSum _ (fun j hj => hBoth j (Finset.mem_range.mp hj))]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [integral_add (hOneA j hj') (hOneH j hj')]
  change (∫ ω, A j ω * (B (t (j+1)) ω - B (t j) ω) ∂P) +
    (∫ ω, H j ω * ((B (t (j+1)) ω - B (t j) ω)^2 - ((t (j+1) : ℝ) - t j)) ∂P) = 0
  rw [hB.integral_mul_sub_eq_zero (ht (Nat.le_succ j)) (hA j hj').stronglyMeasurable,
    hB.integral_mul_sq_sub_sub_eq_zero (ht (Nat.le_succ j)) (hH j hj'), add_zero]

private theorem abs_two_mul_le_weighted_squares (a b δ : ℝ) (hδ : 0 < δ) :
    |2*a*b| ≤ δ*a^2 + b^2/δ := by
  apply le_of_mul_le_mul_left _ hδ
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_add]
  have hCancel : δ * (b^2 / δ) = b^2 := by field_simp [hδ.ne']
  rw [hCancel]
  have hSq : (δ * |a| - |b|)^2 = δ*(δ*a^2) - δ*(2 * |a| * |b|) + b^2 := by
    rw [← sq_abs a, ← sq_abs b]
    ring
  linarith only [sq_nonneg (δ * |a| - |b|), hSq]

/-- Adding an increment of bounded variation to the Brownian increment only changes
its quadratic term by a mixed error and the square of that variation. The free positive
parameter lets the Brownian cost be made small before the mesh is refined. -/
theorem shortRange_abs_sq_add_sub_sq_le (a b δ : ℝ) (hδ : 0 < δ) :
    |(a+b)^2 - a^2| ≤ δ*a^2 + (1 + δ⁻¹)*b^2 := by
  rw [show (a+b)^2 - a^2 = 2*a*b + b^2 by ring]
  calc
    _ ≤ |2 * a * b| + |b^2| := abs_add_le (2 * a * b) (b^2)
    _ = |2 * a * b| + b^2 := by rw [abs_of_nonneg (sq_nonneg b)]
    _ ≤ δ*a^2 + b^2 / δ + b^2 := add_le_add (abs_two_mul_le_weighted_squares a b δ hδ) le_rfl
    _ = _ := by ring

end LevyProbe
