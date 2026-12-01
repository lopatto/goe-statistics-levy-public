module

public import Limiting.AngularProfileExtension
public import Limiting.AngularStablePolar

/-! Positive weighted-profile bounds for the angular integral operator. -/

@[expose] public section
noncomputable section

namespace LevyProbe

/-- A realization of the manuscript's angular integral on a spectral domain
and the positive weighted graph. -/
def IsWeightedAngularUpsilonOn (β : ℝ) {r : ℝ} (hr : r < 1) (Z : Set ℂ)
    (U : ℂ → AngularProfilePair → AngularProfilePair) : Prop :=
  ∀ z ∈ Z, ∀ F : AngularProfilePair,
    F ∈ angularWeightedGraphSpace hr → (∀ a : AngularSegment, 0 < (F.1 a).re) →
    U z F ∈ angularWeightedGraphSpace hr ∧ ∀ a : AngularSegment,
    angularProfileValueEval a (U z F) = angularUpsilonTransform β z
      (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a)

/-- The open-half-plane realization used by the positive-height local law. -/
def IsWeightedAngularUpsilon (β : ℝ) {r : ℝ} (hr : r < 1)
    (U : ℂ → AngularProfilePair → AngularProfilePair) : Prop :=
  IsWeightedAngularUpsilonOn β hr {z : ℂ | 0 < z.im} U

/-- A uniform Lipschitz bound on bounded positive profiles for a spectral domain. -/
def UniformPositiveAngularLipschitzOn {V : Type*} [NormedAddCommGroup V]
    {r : ℝ} (hr : r < 1) (Z : Set ℂ) (ε : ℝ) (U : ℂ → AngularProfilePair → V) : Prop :=
  ∀ d K : ℝ, 0 < d → 0 < K → ∃ L : ℝ, 0 ≤ L ∧
    ∀ z ∈ Z, ‖z‖ ≤ ε⁻¹ → ∀ F G : AngularProfilePair,
    F ∈ angularWeightedGraphSpace hr → G ∈ angularWeightedGraphSpace hr →
    ‖F‖ ≤ K → ‖G‖ ≤ K → (∀ a : AngularSegment, d ≤ (F.1 a).re) →
    (∀ a : AngularSegment, d ≤ (G.1 a).re) → ‖U z F-U z G‖ ≤ L*‖F-G‖

/-- The open-half-plane bound used in the Gaussian expectation estimate. -/
def UniformPositiveAngularLipschitz {V : Type*} [NormedAddCommGroup V]
    {r : ℝ} (hr : r < 1) (ε : ℝ) (U : ℂ → AngularProfilePair → V) : Prop :=
  UniformPositiveAngularLipschitzOn hr {z : ℂ | 0 < z.im} ε U

end LevyProbe
