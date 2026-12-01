module

public import Gaussian.ShortRangeNativeMaskGuards

/-! Exact containment for the rounded original drift and core bands. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- The original outer classical grid, source cutoff and central omitted-force
core are symmetric bands around the same rank. The necessary endpoint
inequalities use the actual finite labels. -/
theorem shortRange_native_coreGeometry {n k A J K : ℕ} (origin : Fin n)
    (hK : K ≤ origin.val) (hn : origin.val+K < n)
    (hA : A+k+1 ≤ J) (hJ : J+k ≤ K) :
    let left := origin.val-J
    let right := origin.val+J
    let outerLeft := origin.val-K
    let outerRight := origin.val+K
    left ≤ right ∧ right < n ∧
    outerLeft+k ≤ left ∧ right+k ≤ outerRight ∧
    ∀ i : Fin n, Nat.dist i.val origin.val ≤ A →
      i.val ∈ Icc left right ∧ outerLeft+k+1 ≤ i.val ∧ i.val+k ≤ outerRight := by
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro i hi
  unfold Nat.dist at hi
  exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

end LevyProbe
