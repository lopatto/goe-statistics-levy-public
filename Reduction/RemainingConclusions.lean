module

public import Reduction.Alpha12Delocalization
public import Reduction.Contracts
import all Reduction

/-! Section 3 reductions in terms of the centered Gaussian flow and near-zero local law. -/

@[expose] public section

open Set

namespace LevyProbe

/-- Both original conclusions of Theorem 2.4 follow from the centered
Gaussian-flow comparison. Every other input to the reduction is proved here. -/
theorem alpha12_of_gaussianFlowAtZero (flow : GaussianFlowAtZero)
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (law : EntryLaw α)
    (lo hi : ℝ) (hK : lo ≤ hi) (h0 : 0 ∉ Icc lo hi) :
    Delocalized (levySequence law) (Icc lo hi) ∧
      ∀ E ∈ Icc lo hi, FixedEnergyUniversal (levySequence law) (fun _ => density α) E :=
  reduceAlpha12 ⟨isotropicGaussianLaw, flow⟩ hα₁ hα₂ law lo hi hK h0

/-- `alpha12` part (2), given the centered Gaussian-flow comparison. -/
theorem alpha12_universality_of_gaussianFlowAtZero (flow : GaussianFlowAtZero)
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (law : EntryLaw α)
    (lo hi : ℝ) (hK : lo ≤ hi) (h0 : 0 ∉ Icc lo hi) :
    ∀ E ∈ Icc lo hi, FixedEnergyUniversal (levySequence law) (fun _ => density α) E :=
  (alpha12_of_gaussianFlowAtZero flow hα₁ hα₂ law lo hi hK h0).2

/-- `alpha02` part (1), given the near-zero local law. -/
theorem alpha02_delocalization_of_smallLocal (small : SmallLocal) :
    ∃ A : Set ℝ, A ⊆ Ioo 0 2 ∧ A.Countable ∧
      (∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A → ∃ c > 0, ∀ law : EntryLaw α,
        Delocalized (levySequence law) (Icc (-c) c) :=
  reduceAlpha02Delocalized isotropicGaussianLaw small

/-- `alpha02` uses the same exceptional set and window for both parts. -/
theorem alpha02_of_smallLocal_and_gaussianFlowAtZero
    (small : SmallLocal) (flow : GaussianFlowAtZero) :
    ∃ A : Set ℝ, A ⊆ Ioo 0 2 ∧ A.Countable ∧
      (∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A → ∃ c > 0, ∀ law : EntryLaw α,
        Delocalized (levySequence law) (Icc (-c) c) ∧
          ∀ E ∈ Icc (-c) c, FixedEnergyUniversal (levySequence law) (fun _ => density α) E :=
  reduceAlpha02 ⟨isotropicGaussianLaw, flow⟩ ⟨small⟩

end LevyProbe
