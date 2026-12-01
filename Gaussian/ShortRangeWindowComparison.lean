module

public import Gaussian.DysonWindowCenteredMasked
public import Gaussian.ShortRangeForcedStability

/-! The shortened and centered full windows differ only by the interior omitted force. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Two ordered masked paths with the same initial data and noise differ by at most the
horizon times the sup size of their forcing difference. -/
theorem AdditiveDriftWindowSolves.norm_sub_le_of_masked_forcing
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (J : Fin n → Finset (Fin n))
    (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j) {N : ℝ} (hN : 0 ≤ N)
    {d : Fin n → ℝ} {B F G X Y : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) d
      (B+dysonWindowSignalPrimitive hT F) X)
    (hY : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) d
      (B+dysonWindowSignalPrimitive hT G) Y)
    (hsX : ∀ t, StrictMono (X t)) (hsY : ∀ t, StrictMono (Y t)) :
    ‖X-Y‖ ≤ T*‖F-G‖ := by
  let x := extendDysonWindowPath hT X
  let y := extendDysonWindowPath hT Y
  let f (t : ℝ) := extendDysonWindowPath hT F t - extendDysonWindowPath hT G t
  let R (t : ℝ) := shortRangeMaskedComparisonRate J N (x t) (y t)
  let dxy (t : ℝ) := x t-y t
  let z (_ : ℝ) : Fin n → ℝ := 0
  have hs := hX.shortRangeMasked_difference hT J N hY (fun t => (hsX t).injective)
    (fun t => (hsY t).injective)
  have hRate : Continuous R := continuous_shortRangeMaskedComparisonRate J N
    (continuous_extendDysonWindowPath hT X) (continuous_extendDysonWindowPath hT Y)
    (fun t => (hsX (projIcc 0 T hT t)).injective) (fun t => (hsY (projIcc 0 T hT t)).injective)
  have hR (i j : Fin n) : ContinuousOn (fun t => R t i j) (Icc 0 T) :=
    ((continuous_apply j).comp ((continuous_apply i).comp hRate)).continuousOn
  have hSym (t : ℝ) (_ : t ∈ Icc 0 T) (i j : Fin n) : R t i j = R t j i :=
    shortRangeMaskedComparisonRate_symm hJ N _ _ i j
  have hPos (t : ℝ) (_ : t ∈ Icc 0 T) (i j : Fin n) : 0 ≤ R t i j :=
    shortRangeMaskedComparisonRate_nonneg J hN (hsX (projIcc 0 T hT t)).monotone
      (hsY (projIcc 0 T hT t)).monotone i j
  have hZero : ShortRangeForcedSolutionOn R z z (Icc 0 T) := by
    intro t ht
    convert hasDerivWithinAt_const t (Icc (0:ℝ) T) (0 : Fin n → ℝ) using 1
    ext i
    simp [z,shortRangeGenerator]
  have hInit : dxy 0 = z 0 := by
    have h0 : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
    change extendDysonWindowPath hT X 0 - extendDysonWindowPath hT Y 0 = 0
    rw [extendDysonWindowPath_of_mem hT _ h0,extendDysonWindowPath_of_mem hT _ h0,hX.initial,hY.initial,sub_self]
  have hFor : ContinuousOn f (Icc 0 T) :=
    ((continuous_extendDysonWindowPath hT F).sub (continuous_extendDysonWindowPath hT G)).continuousOn
  have hBnd (t : ℝ) (_ : t ∈ Icc 0 T) :
      ‖shortRangeGenerator (fun i j => R t i j-R t i j) (z t) + (f t-z t)‖ ≤ ‖F-G‖ := by
    have h0 : shortRangeGenerator (fun i j => R t i j-R t i j) (z t) = 0 := by
      ext i
      simp [z,shortRangeGenerator]
    rw [h0,zero_add]
    change ‖(F-G) (projIcc 0 T hT t) - 0‖ ≤ ‖F-G‖
    rw [sub_zero]
    exact ContinuousMap.norm_coe_le_norm (F-G) (projIcc 0 T hT t)
  apply (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg _))).2
  intro t
  have h := ShortRangeForcedSolutionOn.norm_sub_le_of_perturbation hT hs hZero hInit
    hR hR hSym hPos hFor continuousOn_const (norm_nonneg _) hBnd t.property
  change ‖extendDysonWindowPath hT X t.val-extendDysonWindowPath hT Y t.val-0‖ ≤
    (t.val-0)*‖F-G‖ at h
  rw [extendDysonWindowPath_of_mem hT _ t.property,extendDysonWindowPath_of_mem hT _ t.property,
    sub_zero,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _))

/-- LSY (3.51). The residual force is zero on the exterior ranks. -/
theorem shortRangeExteriorForcePath_sub_full {n : ℕ} {T : ℝ}
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) (N : ℝ) (Z : DysonWindowPath n T)
    (m : C(Icc (0:ℝ) T,ℝ)) (t : Icc (0:ℝ) T) (i : Fin n) :
    (shortRangeExteriorForcePath J ext N Z m-shortRangeExteriorForcePath J Finset.univ N Z m) t i =
      if i ∈ ext then 0 else -shortRangeExteriorForcePath J Finset.univ N Z m t i := by
  unfold shortRangeExteriorForcePath
  let y := dysonWindowCoordinate i (shortRangeMaskedRepulsionPath (fun i => Finset.univ \ J i) N Z)+m
  change (if i ∈ ext then y else 0) t - (if i ∈ Finset.univ then y else 0) t =
    if i ∈ ext then 0 else -(if i ∈ Finset.univ then y else 0) t
  by_cases h : i ∈ ext
  · simp [h]
  · simp [h]

/-- LSY (3.52). The exact shortened path is close to the centered full path once the
interior omitted-force error is small. -/
theorem norm_shortRangeWindow_sub_centered_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    (ext : Finset (Fin n)) {d : Fin n → ℝ} {B Z X : DysonWindowPath n T}
    (hZ : ((d,B),Z) ∈ dysonWindowSolutionGraph n hT) (m : C(Icc (0:ℝ) T,ℝ))
    (hX : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J (n:ℝ)) d
      (B+dysonWindowSignalPrimitive hT (shortRangeExteriorForcePath J ext (n:ℝ) Z m)) X)
    (hsX : ∀ t, StrictMono (X t)) :
    ‖X-dysonWindowCenteredByRate hT Z m‖ ≤ T *
      ‖shortRangeExteriorForcePath J ext (n:ℝ) Z m-shortRangeExteriorForcePath J Finset.univ (n:ℝ) Z m‖ := by
  have hY := dysonWindowCenteredByRate_solves_masked hT J hZ m
  have hsY (t : Icc (0:ℝ) T) : StrictMono (dysonWindowCenteredByRate hT Z m t) := by
    apply dysonWindowCenteredByRate_strictMono hT m t
    have h := hZ.2.strictMono t.val t.property
    rw [extendDysonWindowPath_of_mem hT _ t.property] at h
    exact h
  exact hX.norm_sub_le_of_masked_forcing hT J hJ (Nat.cast_nonneg _) hY hsX hsY

end LevyProbe
