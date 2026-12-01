module

public import CanonicalDefinitions
import Reduction.Alpha02Delocalization
import Gaussian.LSYFixedEnergyFlow

@[expose] public section

open Set

namespace LevyProbe

/-- `alpha12`: complete delocalization and fixed-energy GOE universality away from zero. -/
theorem alpha12 {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (law : EntryLaw α)
    (lo hi : ℝ) (hK : lo ≤ hi) (h0 : 0 ∉ Icc lo hi) :
    Delocalized (levySequence law) (Icc lo hi) ∧
      ∀ E ∈ Icc lo hi, FixedEnergyUniversal (levySequence law) (fun _ => density α) E := by
  exact alpha12_of_gaussianFlowAtZero LevyProbe.gaussianFlowAtZero_lsy hα₁ hα₂ law lo hi hK h0

/-- `alpha02`: both conclusions in a window depending only on the nonexceptional exponent. -/
theorem alpha02 :
    ∃ A : Set ℝ, A ⊆ Ioo 0 2 ∧ A.Countable ∧
      (∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A → ∃ c > 0, ∀ law : EntryLaw α,
        Delocalized (levySequence law) (Icc (-c) c) ∧
          ∀ E ∈ Icc (-c) c, FixedEnergyUniversal (levySequence law) (fun _ => density α) E := by
  exact alpha02_of_gaussianFlowAtZero LevyProbe.gaussianFlowAtZero_lsy

end LevyProbe
