module

public import EntryLaw.SmallAlphaFixedHeightProfile
public import Limiting.WeightedAngularUpsilon
public import Limiting.WeightedBetaUpsilonLinearization
public import Limiting.WeightedBetaUpsilonAnchor
import Limiting.SmallParameterBranch

/-! The original near-zero angular branch and uniform residual stability on a
single neighborhood of its positive seed. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Real

namespace LevyProbe

-- The exact weighted-subtype and ambient norm conversions in this single
-- assembled branch exceed Lean's default elaboration budget.
set_option maxHeartbeats 350000 in
/-- `estimategzfomega`, `gzfestimate`: the exact angular map has a positive
fixed-point branch near zero and a uniform inverse residual estimate in a
common ball. The derivative-space inverse works at every exponent in the
stated range. -/
theorem exists_smallWeightedAngularBranch {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) :
    ∃ U, IsWeightedAngularUpsilon β hr₁ U ∧ (∀ ε, UniformPositiveAngularLipschitz hr₁ ε U) ∧
    ∃ t > 0, t ≤ 1 ∧ ∃ radius > 0, ∃ S > 0, ∃ K > 0, ∃ L ≥ 0,
      ∃ Ω : ℂ → AngularProfilePair,
      let q := angularZeroSeedValue β
      let seed := angularConstantProfile (q:ℂ)
      ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ t →
        Ω z ∈ angularWeightedGraphSpace hr₁ ∧ U z (Ω z) = Ω z ∧
        ‖Ω z-seed‖ ≤ min (radius/8) (L*‖z‖) ∧ ‖Ω z‖ ≤ K ∧
        (∀ a : AngularSegment, q/2 ≤ ((Ω z).1 a).re) ∧
        (∀ F : AngularProfilePair, F ∈ angularWeightedGraphSpace hr₁ →
          ‖F-seed‖ ≤ radius → U z F = F → F = Ω z) ∧
        ∀ F : AngularProfilePair, F ∈ angularWeightedGraphSpace hr₁ →
          ‖F-Ω z‖ ≤ radius → ‖F-Ω z‖ ≤ S*‖F-U z F‖ := by
  obtain ⟨U,hU,hLip⟩ := exists_exactWeightedAngularUpsilon hβ hβ₁ hr hr₁
  refine ⟨U,hU,hLip,?_⟩
  let G := angularWeightedGraphSpace hr₁
  let q := angularZeroSeedValue β
  let seed := weightedBetaGraphConstant hr hr₁ (q:ℂ)
  let Ug := weightedBetaGraphUpsilon hr₁ U
  let F (z : ℂ) (x : G) := x-Ug z x
  let B := weightedBetaGraphOperator hβ hβ₁ hr hr₁
  let D : G →L[ℂ] G := 1+B
  have hUnit : IsUnit D := isUnit_one_add_weightedBetaGraphOperator hβ hβ₁ hr hr₁
  obtain ⟨d,hd⟩ := hUnit
  let u : G ≃L[ℂ] G := ContinuousLinearEquiv.ofUnit d
  have hUmap (x : G) : u x = x+B x := by
    change (d : G →L[ℂ] G) x = _
    rw [hd]
    rfl
  have hq : 0 < q := angularZeroSeedValue_pos hβ hβ₁
  have hSeed : (seed : AngularProfilePair) = angularConstantProfile (q:ℂ) := by
    rw [weightedBetaGraphConstant_coe]
    rfl
  have hFloor (x : G) (hx : x ∈ closedBall seed (q/2)) (a : AngularSegment) :
      q/2 ≤ (x.val.1 a).re := by
    have hx' : ‖x-seed‖ ≤ q/2 := by simpa [dist_eq_norm] using hx
    linarith [realFloor_of_norm_sub_weightedBetaGraphConstant_le hr hr₁ x hx' a]
  obtain ⟨A,hA,hApprox⟩ := exists_norm_weightedBetaGraphUpsilon_linearization_sub_le
    hβ hβ₁ hr hr₁ (half_pos hq) (half_le_self hq.le) hU (hLip 1)
  obtain ⟨C,hC,hAtSeed⟩ := exists_norm_weightedBetaGraphUpsilon_seed_sub_le hβ hβ₁ hr hr₁ hU
  let good : Set ℂ := {z | 0 < z.im}
  have hResidual (z : ℂ) (hz : z ∈ good) (hZ : ‖z‖ ≤ 1) (x : G)
      (hx : x ∈ closedBall seed (q/2)) (y : G) (hy : y ∈ closedBall seed (q/2)) :
      ‖F z x-F z y-u (x-y)‖ ≤ A*(‖z‖+‖x-seed‖+‖y-seed‖)*‖x-y‖ := by
    have heq : F z x-F z y-u (x-y) = -(Ug z x-Ug z y+B (x-y)) := by
      rw [hUmap]
      dsimp [F]
      abel
    rw [heq,norm_neg]
    exact hApprox z hz hZ x y (hFloor x hx) (hFloor y hy)
  have hAt (z : ℂ) (hz : z ∈ good) (_ : ‖z‖ ≤ 1) : ‖F z seed‖ ≤ C*‖z‖ := by
    simpa only [F,norm_sub_rev] using hAtSeed z hz
  obtain ⟨a,ha,haBound,δ,hδ,hδBound,Ωg,hΩ⟩ := exists_residual_branch_of_local_linearization
    u F seed good (half_pos hq) zero_lt_one hA hC hResidual hAt
  let Ω (z : ℂ) : AngularProfilePair := Ωg z
  let radius := a/2
  let Q := 2*‖u.symm.toContinuousLinearMap‖
  let L := Q*C
  let t := min δ (radius/(8*max 1 L))
  let S := Q+1
  let K := ‖seed‖+a+1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hL : 0 ≤ L := mul_nonneg hQ hC
  have hRadius : 0 < radius := half_pos ha
  have hMax : 0 < max 1 L := zero_lt_one.trans_le (le_max_left _ _)
  have ht : 0 < t := lt_min hδ (by positivity)
  refine ⟨t,ht,(min_le_left ..).trans hδBound,radius,hRadius,S,by dsimp [S]; linarith,
    K,by dsimp [K]; positivity,L,hL,Ω,?_⟩
  dsimp only
  intro z hz hZ
  obtain ⟨hBall,hEq,hRate,hStab⟩ := hΩ z hz (hZ.trans (min_le_left ..))
  have hNear : ‖Ωg z-seed‖ ≤ radius/8 := by
    refine hRate.trans ?_
    change L*‖z‖ ≤ radius/8
    have htR := hZ.trans (min_le_right δ (radius/(8*max 1 L)))
    calc
      _ ≤ max 1 L*(radius/(8*max 1 L)) :=
        mul_le_mul (le_max_right _ _) htR (norm_nonneg _) hMax.le
      _ = _ := by field_simp
  have hPos (x : G) (hx : x ∈ closedBall seed a) :
      ∀ v : AngularSegment, 0 < (x.val.1 v).re :=
    fun v => (half_pos hq).trans_le (hFloor x (hx.trans haBound) v)
  have hOrbit : Ug z (Ωg z) = Ωg z := (sub_eq_zero.mp hEq).symm
  have hFix : U z (Ω z) = Ω z := by
    have h := congrArg (fun f : G => (f:AngularProfilePair)) hOrbit
    rw [weightedBetaGraphUpsilon_coe hU hz _ (hPos _ hBall)] at h
    exact h
  have hΩK : ‖Ω z‖ ≤ K := by
    have h := norm_add_le (Ωg z-seed) seed
    rw [sub_add_cancel] at h
    change ‖Ωg z‖ ≤ ‖seed‖+a+1
    have hBox : ‖Ωg z-seed‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm] using hBall
    linarith only [h,hBox]
  refine ⟨(Ωg z).property,hFix,?_,hΩK,hFloor _ (hBall.trans haBound),?_,?_⟩
  · rw [← hSeed]
    exact le_min hNear hRate
  · intro x hx hxN hxFix
    let X : G := ⟨x,hx⟩
    have hX : X ∈ closedBall seed a := by
      have hNorm : ‖X-seed‖ ≤ radius := by
        change ‖x-(seed:AngularProfilePair)‖ ≤ radius
        rw [hSeed]
        exact hxN
      simpa only [mem_closedBall,dist_eq_norm] using hNorm.trans (show radius ≤ a by
        change a/2 ≤ a
        linarith only [ha])
    have hFX : F z X = 0 := by
      apply Subtype.ext
      change x-(Ug z X : AngularProfilePair) = 0
      rw [weightedBetaGraphUpsilon_coe hU hz _ (hPos _ hX),hxFix,sub_self]
    have hZero : ‖X-Ωg z‖ ≤ 0 := by
      calc
        _ ≤ Q*‖F z X‖ := hStab X hX
        _ = 0 := by rw [hFX,norm_zero,mul_zero]
    have hEqX : X = Ωg z :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hZero (norm_nonneg _)))
    exact congrArg (fun v : G => (v:AngularProfilePair)) hEqX
  · intro x hx hNearX
    let X : G := ⟨x,hx⟩
    have hX : X ∈ closedBall seed a := by
      have hSum := norm_add_le (X-Ωg z) (Ωg z-seed)
      rw [sub_add_sub_cancel] at hSum
      rw [mem_closedBall,dist_eq_norm]
      have hNext : ‖X-Ωg z‖ ≤ a/2 := hNearX
      have hSeedRate : ‖Ωg z-seed‖ ≤ a/2/8 := hNear
      linarith only [hSum,hNext,hSeedRate,ha]
    have hN := hStab X hX
    change ‖x-Ω z‖ ≤ Q*‖x-(Ug z X:AngularProfilePair)‖ at hN
    rw [weightedBetaGraphUpsilon_coe hU hz _ (hPos _ hX)] at hN
    exact hN.trans (mul_le_mul_of_nonneg_right
      (show Q ≤ S by change Q ≤ Q+1; linarith) (norm_nonneg _))

end LevyProbe
