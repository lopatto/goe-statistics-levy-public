module

public import Gaussian.ShortRangeOriginalForceBudgets
public import Gaussian.ShortRangeIndexMaskBridges

/-! The original exterior force on the common whole-window rigidity event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace LevyProbe

/-- The actual omitted neighbors have the gap supplied by the surrounding
classical grid. Thus the exterior force obeys the global inverse-gap bound
on every row, and the original logarithmic bound on rows where the local
law holds. These are LSY (3.75) and (3.76) before the numerical power choices. -/
theorem shortRange_exteriorForce_bounds_of_classical_corridor
    {n left right radius outerLeft outerRight bulkLeft bulkRight : ℕ} {T : ℝ}
    (hLR : left ≤ right) (hLeft : outerLeft+radius ≤ left) (hRight : right+radius ≤ outerRight)
    (hRadius : 0 < radius) (ext : Finset (Fin n))
    (Z : DysonWindowPath n T) (hZ : ∀ t, StrictMono (Z t))
    (m : C(Icc (0:ℝ) T,ℝ)) (t : Icc (0:ℝ) T) (γ : Fin n → ℝ)
    (μ : Measure ℝ) {mesh error A M R : ℝ} (hMesh : 0 < mesh) (hA : 0 ≤ A)
    (hError : 4*error ≤ mesh*(radius:ℝ))
    (hRigid : ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |Z t i-γ i| ≤ error)
    (hSpacing : ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      mesh*(Nat.dist i.val j.val : ℝ) ≤ |γ i-γ j|)
    (hRate : |m t| ≤ M) :
    let h := mesh*(radius:ℝ)/2
    let J := shortRangeIndexNeighbors (n:=n) left right radius
    let F := shortRangeExteriorForcePath J ext (n:ℝ) Z m
    let z (i : Fin n) (y : ℝ) := (Z t i:ℂ)+(y:ℂ)*Complex.I
    h ≤ 1 → R ≤ (n:ℝ)*h →
    (∀ i : Fin n, i.val ∈ Icc bulkLeft bulkRight → ∀ y ∈ Icc h 1,
      (spectralMeasureStieltjes μ (z i y)).im ≤ A ∧
        ‖stieltjesVector (Z t) (z i y)-spectralMeasureStieltjes μ (z i y)‖ ≤ R/((n:ℝ)*y)) →
    (∀ i : Fin n, |F t i| ≤ h⁻¹+M) ∧
      ∀ i : Fin n, i.val ∈ Icc bulkLeft bulkRight →
        |F t i| ≤ 4+4*(A+1)+10*(A+1)*Real.log (1/h)+M := by
  intro h J F z hSmall hSize hReg
  have hR : (0:ℝ) < radius := by exact_mod_cast hRadius
  have hh : 0 < h := by dsimp only [h]; positivity
  have hGaps (i j : Fin n) (hj : j ∈ Finset.univ \ J i) (hji : j ≠ i) : h ≤ |Z t i-Z t j| :=
    abs_particle_gap_ge_of_omitted_neighbors hji.symm hLR hLeft hRight hj hRadius
      (Z t) γ (hZ t) hMesh.le hError hRigid hSpacing
  have hSimple (u : Icc (0:ℝ) T) : Function.Injective (Z u) := (hZ u).injective
  refine ⟨fun i => abs_shortRangeExteriorForcePath_le_of_omitted_gap J ext hSimple m t i hh hRate
    (fun _ j hj hji => hGaps i j hj hji),fun i hi => ?_⟩
  exact abs_shortRangeExteriorForcePath_le_of_local_law J ext hSimple m t i μ hh hSmall hA hRate
    hSize (hGaps i) (fun y hy => (hReg i hi y hy).1) (fun y hy => (hReg i hi y hy).2)

end LevyProbe
