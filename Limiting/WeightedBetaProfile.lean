module

public import Limiting.WeightedBetaCoordinate

/-! A base value and weighted derivative parameterize the angular graph. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

instance seminormedAddCommGroup_angularWeightedGraphSpace {r : ℝ} (hr : r < 1) : SeminormedAddCommGroup (angularWeightedGraphSpace hr) :=
  NormedAddCommGroup.toSeminormedAddCommGroup

instance topologicalAddGroup_angularWeightedGraphSpace {r : ℝ} (hr : r < 1) : IsTopologicalAddGroup (angularWeightedGraphSpace hr) :=
  Topology.IsInducing.isTopologicalAddGroup
    (angularWeightedGraphSpace hr).subtype.toAddMonoidHom Topology.IsInducing.subtypeVal

instance completeSpace_angularWeightedGraphSpace {r : ℝ} (hr : r < 1) : CompleteSpace (angularWeightedGraphSpace hr) :=
  (isClosed_angularWeightedGraphSpace hr).completeSpace_coe

instance normedSpace_angularWeightedGraphSpace {r : ℝ} (hr : r < 1) : NormedSpace ℂ (angularWeightedGraphSpace hr) where
  norm_smul_le a F := norm_smul_le a (F : AngularProfilePair)

/-- The anchor for the angular primitive. -/
def angularSegmentLeft : AngularSegment := ⟨0, le_rfl, zero_le_one⟩

/-- The compatible graph is determined by the value at the anchor and the
continuous weighted derivative. -/
def weightedBetaProfileCoordinates {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    angularWeightedGraphSpace hr₁ ≃L[ℂ] ℂ × weightedBetaDerivativeSpace r := by
  let G := angularWeightedGraphSpace hr₁
  let W := weightedBetaDerivativeSpace r
  let L₁ : G →L[ℂ] ℂ := (angularProfileValueEval angularSegmentLeft).comp G.subtypeL
  let L₂ : G →L[ℂ] W :=
    ((ContinuousLinearMap.snd ℂ _ _).comp G.subtypeL).codRestrict W fun F =>
      mem_weightedBetaDerivativeSpace.mpr fun _ =>
        ((mem_angularWeightedGraphSpace_iff hr₁ _).mp F.property).2
  let L : G →L[ℂ] ℂ × W := L₁.prod L₂
  let R₂ : ℂ × W →L[ℂ] AngularContinuousFunctions :=
    W.subtypeL.comp (ContinuousLinearMap.snd ℂ ℂ W)
  let R₁ : ℂ × W →L[ℂ] AngularContinuousFunctions :=
    (ContinuousLinearMap.const ℂ AngularSegment).comp (ContinuousLinearMap.fst ℂ ℂ W) +
      (angularWeightedPrimitiveCLM hr₁).comp R₂
  let R : ℂ × W →L[ℂ] G := (R₁.prod R₂).codRestrict G fun c => by
    apply (mem_angularWeightedGraphSpace_iff hr₁ _).mpr
    refine ⟨fun x => ?_, mem_weightedBetaDerivativeSpace.mp c.2.property hr⟩
    change c.1 + angularWeightedPrimitive hr₁ c.2 x =
      (c.1 + angularWeightedPrimitive hr₁ c.2 angularSegmentLeft) +
        angularWeightedPrimitive hr₁ c.2 x
    simp [angularSegmentLeft]
  exact
    { toFun := L
      invFun := R
      map_add' := map_add L
      map_smul' := map_smul L
      continuous_toFun := L.continuous
      continuous_invFun := R.continuous
      left_inv := by
        intro F
        apply Subtype.ext
        apply Prod.ext
        · ext x
          exact (((mem_angularWeightedGraphSpace_iff hr₁ _).mp F.property).1 x).symm
        · rfl
      right_inv := by
        rintro ⟨c, D⟩
        apply Prod.ext
        · change c + angularWeightedPrimitive hr₁ D angularSegmentLeft = c
          simp [angularSegmentLeft]
        · rfl }

@[simp] theorem weightedBetaProfileCoordinates_fst {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (F : angularWeightedGraphSpace hr₁) :
    (weightedBetaProfileCoordinates hr hr₁ F).1 = F.val.1 angularSegmentLeft :=
  rfl

@[simp] theorem weightedBetaProfileCoordinates_snd {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (F : angularWeightedGraphSpace hr₁) :
    ((weightedBetaProfileCoordinates hr hr₁ F).2 : AngularContinuousFunctions) = F.val.2 :=
  rfl

@[simp] theorem weightedBetaProfileCoordinates_symm_fst {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (c : ℂ × weightedBetaDerivativeSpace r) (x : AngularSegment) :
    ((weightedBetaProfileCoordinates hr hr₁).symm c).val.1 x =
      c.1 + angularWeightedPrimitive hr₁ c.2 x :=
  rfl

@[simp] theorem weightedBetaProfileCoordinates_symm_snd {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (c : ℂ × weightedBetaDerivativeSpace r) :
    ((weightedBetaProfileCoordinates hr hr₁).symm c).val.2 =
      (c.2 : AngularContinuousFunctions) :=
  rfl

end LevyProbe
