module

public import Gaussian.ShortRangeIndexSobolev

/-! Original index ranges for the LSY block and final short-time smoothing. -/

@[expose] public section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- The half-cutoff energy block accommodates the discarded source
mass and the discarded observation mass at the same time. Every rank
contributing to the final near row remains an admissible observer. -/
theorem shortRange_comparison_block_geometry
    {n ell finalRadius : ℕ} (hEll : 16 ≤ ell) (hFinal : finalRadius ≤ ell/10)
    (source row : Fin n) (hRow : Nat.dist row.val source.val ≤ ell/10)
    (observer : Fin n) (hObserver : observer ∈ shortRangeIndexBlock row finalRadius) :
    let blockRadius := ell/2
    let tailRadius := ell/8
    0 < blockRadius ∧ 2*blockRadius ≤ ell ∧ ell ≤ 2*blockRadius+1 ∧
      0 < tailRadius ∧ ell ≤ 16*tailRadius ∧
      Nat.dist observer.val source.val+tailRadius+tailRadius ≤ blockRadius := by
  intro blockRadius tailRadius
  have hNear : Nat.dist observer.val row.val ≤ finalRadius := by
    rw [Nat.dist_comm]
    exact (Finset.mem_filter.mp hObserver).2
  have hTriangle := Nat.dist.triangle_inequality observer.val row.val source.val
  dsimp only [blockRadius,tailRadius]
  omega

/-- The comparison block around any admissible observer remains in
the single larger centered rigidity window. -/
theorem shortRange_comparison_block_mem_centered
    {n center focus observerOffset blockRadius : ℕ}
    (source observer : Fin n) (hSource : Nat.dist source.val center ≤ focus)
    (hObs : Nat.dist observer.val source.val ≤ observerOffset)
    (i : Fin n) (hi : i ∈ shortRangeIndexBlock observer blockRadius) :
    Nat.dist i.val center ≤ focus+observerOffset+blockRadius := by
  have hi' : Nat.dist i.val observer.val ≤ blockRadius := by
    rw [Nat.dist_comm]
    exact (Finset.mem_filter.mp hi).2
  have hObs' := Nat.dist.triangle_inequality observer.val source.val center
  have hI := Nat.dist.triangle_inequality i.val observer.val center
  omega

end LevyProbe
