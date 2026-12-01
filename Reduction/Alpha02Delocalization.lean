module

public import Local.SmallLocalAssemblyComplete
public import Reduction.RemainingConclusions

/-! The near-zero eigenvector conclusion. -/

@[expose] public section

open Set

namespace LevyProbe

/-- `alpha02` part (1), with the near-zero local law supplied by the
angular fixed-point argument. -/
theorem alpha02_delocalization :
    ∃ A : Set ℝ, A ⊆ Ioo 0 2 ∧ A.Countable ∧
      (∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A → ∃ c > 0, ∀ law : EntryLaw α,
        Delocalized (levySequence law) (Icc (-c) c) :=
  alpha02_delocalization_of_smallLocal smallLocal_via_weightedAngularBranch

/-- `alpha02`: both near-zero conclusions are proved from the centered
fixed-energy Gaussian-flow input, on the same exceptional set and window. -/
theorem alpha02_of_gaussianFlowAtZero (flow : GaussianFlowAtZero) :
    ∃ A : Set ℝ, A ⊆ Ioo 0 2 ∧ A.Countable ∧
      (∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A → ∃ c > 0, ∀ law : EntryLaw α,
        Delocalized (levySequence law) (Icc (-c) c) ∧
          ∀ E ∈ Icc (-c) c, FixedEnergyUniversal (levySequence law) (fun _ => density α) E :=
  alpha02_of_smallLocal_and_gaussianFlowAtZero smallLocal_via_weightedAngularBranch flow

end LevyProbe
