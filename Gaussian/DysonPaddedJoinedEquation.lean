module

public import Gaussian.DysonPaddedJoinedWindow

/-! The joined paths solve exactly the block-diagonal additive equation.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace LevyProbe

private theorem intervalIntegrable_masked_paddedPath {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) (N : ℝ) {X : DysonWindowPath n T}
    (hX : ∀ t, Function.Injective (X t)) (a b : ℝ) :
    IntervalIntegrable (fun t => shortRangeMaskedDysonRepulsion J N (extendDysonWindowPath hT X t)) volume a b := by
  let F := shortRangeMaskedRepulsionPath J N X
  have he : (fun t => shortRangeMaskedDysonRepulsion J N (extendDysonWindowPath hT X t)) =
      extendDysonWindowPath hT F := funext fun t =>
    (shortRangeMaskedRepulsionPath_eval_of_simple J N hX (projIcc 0 T hT t)).symm
  rw [he]
  exact (continuous_extendDysonWindowPath hT F).intervalIntegrable _ _

/-- The native and ghost paths with their restrictions of one padded signal
combine into exactly the decoupled equation of Appendix C. -/
theorem AdditiveDriftWindowSolves.dysonPadded_join {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (center : Fin (n+1)) (N : ℝ) (d : Fin (2*n+1) → ℝ)
    (B : DysonWindowPath (2*n+1) T)
    {X : DysonWindowPath (n+1) T} {Y : DysonWindowPath n T} :
    let i := dysonPaddedRank center
    let j := dysonPaddedGhostRank center
    let B₁ := shortRangeRankTimeProjection (ContinuousMap.id (Icc (0:ℝ) T)) i B
    let B₂ := shortRangeRankTimeProjection (ContinuousMap.id (Icc (0:ℝ) T)) j B
    let Z := dysonPaddedJoinWindow center X Y
    AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) (d ∘ i) B₁ X →
    AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) (d ∘ j) B₂ Y →
    (∀ t, StrictMono (X t)) → (∀ t, StrictMono (Y t)) → (∀ t, StrictMono (Z t)) →
    AdditiveDriftWindowSolves hT
      (shortRangeMaskedDysonRepulsion (dysonSeparatedBlockNeighbors (dysonPaddedNativeRanks center)) N)
      d B Z := by
  intro i j B₁ B₂ Z hX hY hSX hSY hSZ
  let J := dysonSeparatedBlockNeighbors (dysonPaddedNativeRanks center)
  let U := extendDysonWindowPath hT Z
  let U₁ := extendDysonWindowPath hT X
  let U₂ := extendDysonWindowPath hT Y
  have hNative (v : ℝ) (a : Fin (n+1)) :
      shortRangeMaskedDysonRepulsion J N (U v) (i a) = dysonNativeNormalizedRepulsion N (U₁ v) a := by
    unfold shortRangeMaskedDysonRepulsion dysonNativeNormalizedRepulsion
    rw [show J (i a) = (Finset.univ.erase a).map i.toEmbedding from
      dysonSeparatedBlockNeighbors_native center a,Finset.sum_map]
    change N⁻¹*(∑ b ∈ Finset.univ.erase a,
      (Z (projIcc 0 T hT v) (i a)-Z (projIcc 0 T hT v) (i b))⁻¹) = _
    simp only [Z,i,dysonPaddedJoinWindow_native]
    rfl
  have hGhost (v : ℝ) (a : Fin n) :
      shortRangeMaskedDysonRepulsion J N (U v) (j a) = dysonNativeNormalizedRepulsion N (U₂ v) a := by
    unfold shortRangeMaskedDysonRepulsion dysonNativeNormalizedRepulsion
    rw [show J (j a) = (Finset.univ.erase a).map j.toEmbedding from
      dysonSeparatedBlockNeighbors_ghost center a,Finset.sum_map]
    change N⁻¹*(∑ b ∈ Finset.univ.erase a,
      (Z (projIcc 0 T hT v) (j a)-Z (projIcc 0 T hT v) (j b))⁻¹) = _
    simp only [Z,j,dysonPaddedJoinWindow_ghost]
    rfl
  let J₁ (_ : Fin (n+1)) : Finset (Fin (n+1)) := Finset.univ
  let J₂ (_ : Fin n) : Finset (Fin n) := Finset.univ
  have hJ₁ (u : Fin (n+1) → ℝ) : shortRangeMaskedDysonRepulsion J₁ N u = dysonNativeNormalizedRepulsion N u :=
    shortRangeMaskedDysonRepulsion_full_eq_native N u
  have hJ₂ (u : Fin n → ℝ) : shortRangeMaskedDysonRepulsion J₂ N u = dysonNativeNormalizedRepulsion N u :=
    shortRangeMaskedDysonRepulsion_full_eq_native N u
  intro t
  have hI := intervalIntegrable_masked_paddedPath hT J N (fun t => (hSZ t).injective) 0 t.val
  have hI₁ := intervalIntegrable_masked_paddedPath hT J₁ N (fun t => (hSX t).injective) 0 t.val
  have hI₂ := intervalIntegrable_masked_paddedPath hT J₂ N (fun t => (hSY t).injective) 0 t.val
  simp_rw [hJ₁] at hI₁
  simp_rw [hJ₂] at hI₂
  have hp (k : Fin (2*n+1)) :
      (∫ v in (0:ℝ)..t.val, shortRangeMaskedDysonRepulsion J N (U v)) k =
        ∫ v in (0:ℝ)..t.val, shortRangeMaskedDysonRepulsion J N (U v) k :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (2*n+1) => ℝ) k).intervalIntegral_comp_comm hI).symm
  have hp₁ (k : Fin (n+1)) :
      (∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (U₁ v)) k =
        ∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (U₁ v) k :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℝ) k).intervalIntegral_comp_comm hI₁).symm
  have hp₂ (k : Fin n) :
      (∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (U₂ v)) k =
        ∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (U₂ v) k :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) k).intervalIntegral_comp_comm hI₂).symm
  funext k
  obtain ⟨a,rfl⟩ := (dysonPaddedRankEquiv center).surjective k
  cases a with
  | inl a =>
    change Z t (i a) = (d + (B t-B ⟨0,left_mem_Icc.2 hT⟩) +
      ∫ v in (0:ℝ)..t.val, shortRangeMaskedDysonRepulsion J N (U v)) (i a)
    have hx := congrFun (hX t) a
    change X t a = ((d ∘ i)+(B₁ t-B₁ ⟨0,left_mem_Icc.2 hT⟩)+
      ∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (U₁ v)) a at hx
    simp only [B₁,shortRangeRankTimeProjection_apply,ContinuousMap.id_apply,Pi.add_apply,Pi.sub_apply,
      hp₁,Function.comp_apply] at hx
    rw [show Z t (i a) = X t a from dysonPaddedJoinWindow_native center X Y t a]
    simp only [Pi.add_apply,Pi.sub_apply,hp,hNative]
    exact hx
  | inr a =>
    change Z t (j a) = (d + (B t-B ⟨0,left_mem_Icc.2 hT⟩) +
      ∫ v in (0:ℝ)..t.val, shortRangeMaskedDysonRepulsion J N (U v)) (j a)
    have hy := congrFun (hY t) a
    change Y t a = ((d ∘ j)+(B₂ t-B₂ ⟨0,left_mem_Icc.2 hT⟩)+
      ∫ v in (0:ℝ)..t.val, dysonNativeNormalizedRepulsion N (U₂ v)) a at hy
    simp only [B₂,shortRangeRankTimeProjection_apply,ContinuousMap.id_apply,Pi.add_apply,Pi.sub_apply,
      hp₂,Function.comp_apply] at hy
    rw [show Z t (j a) = Y t a from dysonPaddedJoinWindow_ghost center X Y t a]
    simp only [Pi.add_apply,Pi.sub_apply,hp,hGhost]
    exact hy

end LevyProbe
