module

public import Gaussian.ShortRangeExteriorForceDerivative
public import Gaussian.ShortRangeNativeCoreGeometry

/-! The actual exterior drift vanishes on the original exact central band. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- On the exact centered integer core, the actual exterior force is
zero at every time, including when a path lies on a cap. -/
theorem shortRangeExteriorForcePath_eq_zero_of_rank_core
    {n core : ℕ} {T : ℝ} (origin : Fin n) (J : Fin n → Finset (Fin n)) (N : ℝ)
    (Z : DysonWindowPath n T) (m : C(Icc (0:ℝ) T,ℝ)) (t : Icc (0:ℝ) T)
    {i : Fin n} (hi : i.val ∈ Icc (origin.val-core) (origin.val+core)) :
    let ext := Finset.univ.filter (fun j : Fin n => core < Nat.dist j.val origin.val)
    shortRangeExteriorForcePath J ext N Z m t i = 0 := by
  intro ext
  have hDist : Nat.dist i.val origin.val ≤ core := by
    obtain ⟨hL,hR⟩ := hi
    unfold Nat.dist
    omega
  have hNot : i ∉ ext := by
    simp only [ext,Finset.mem_filter,Finset.mem_univ,true_and,not_lt]
    exact hDist
  change (if i ∈ ext then _ else (0 : C(Icc (0:ℝ) T,ℝ))) t = 0
  rw [if_neg hNot,ContinuousMap.zero_apply]

end LevyProbe
