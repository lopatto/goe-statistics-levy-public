module

public import Gaussian.DysonClusterNestedCrossings
public import Gaussian.DysonClusterRationalRestart

/-! A vanishing radius at a finite lifetime crosses each lower level on a finite compatible cap. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- Every positive lower level is crossed strictly before the lifetime, on
some cap which agrees with the entire safe interval up to that crossing. -/
theorem exists_dysonCluster_nestedCrossing_of_left_limit {V : Type*} {s t σ : ℝ}
    (hs : 0 ≤ s) (hsσ : s < σ) (hσt : σ ≤ t)
    (X : ℝ → V) (x : ℕ → ℝ → V) (τ : ℕ → ℝ)
    (hCover : ∀ u < σ, ∃ k, u < τ k) (hEq : ∀ k, EqOn X (x k) (Ico 0 (τ k)))
    (r : V → ℝ) (hZero : Tendsto (r ∘ X) (𝓝[<] σ) (𝓝 0))
    (G : ℝ → V → Prop) (hG : ∀ u ∈ Ico s σ, G u (X u)) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ k, ∃ u ∈ Icc s t, r (x k u) < ℓ ∧ ∀ v ∈ Icc s u, v ≤ τ k ∧ G v (x k v) := by
  have hLow : ∀ᶠ u in 𝓝[<] σ, r (X u) < ℓ := (tendsto_order.mp hZero).2 ℓ hℓ
  have hInside : ∀ᶠ u in 𝓝[<] σ, u ∈ Ioo s σ := Ioo_mem_nhdsLT hsσ
  have hBoth := hInside.and hLow
  obtain ⟨u,hU,hRu⟩ := hBoth.exists
  obtain ⟨k,hk⟩ := hCover u hU.2
  have hEnd : X u = x k u := hEq k ⟨hs.trans hU.1.le,hk⟩
  refine ⟨k,u,⟨hU.1.le,hU.2.le.trans hσt⟩,by rwa [← hEnd],?_⟩
  intro v hv
  have hV := hv.2.trans_lt hk
  have hVeq : X v = x k v := hEq k ⟨hs.trans hv.1,hV⟩
  exact ⟨hV.le,by rw [← hVeq]; exact hG v ⟨hv.1,hv.2.trans_lt hU.2⟩⟩

end LevyProbe
