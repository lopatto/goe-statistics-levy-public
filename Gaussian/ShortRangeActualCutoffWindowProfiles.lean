module

public import Gaussian.ShortRangeDirectedTailWindows
public import Gaussian.ShortRangeActualCutoffPeak
public import Gaussian.ShortRangeActualCutoffFar

/-! The actual selected kernel bounds on every comparison clock, from one common finite-speed event. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open Set
open scoped Matrix

namespace LevyProbe

/-- The large-mask event gives its local peak everywhere on its
elapsed-time window. Each shorter-mask event gives the inverse-square
bound on its clock, with the same selected large kernel, reference
path, coefficients and focus ranks. -/
theorem shortRange_actual_cutoff_profiles_on_windows
    {n : ℕ} {a b : ℝ} (x : ShortRangeParticlePath n a b)
    (hx : x ∈ shortRangeDistinctParticlePaths n a b)
    (z reference : ℝ → Fin n → ℝ) (hZ : ∀ u : Icc a b, z u.val = x u)
    (hCont : ∀ i, ContinuousOn (fun u => z u i) (Icc a b))
    (hOrder : ∀ u ∈ Icc a b, StrictMono (z u))
    (left right : Fin n) (large center focus inner nash core largeSpeed outerLeft outerRight : ℕ)
    (hLarge : 0 < large) (hFocus : focus+2*largeSpeed ≤ inner) (hInner : inner+2*largeSpeed ≤ nash)
    (hNash : nash ≤ core) (hOuter : outerRight < n)
    (hLeft : outerLeft+large ≤ left.val) (hRight : right.val+large ≤ outerRight)
    (hInnerLabels : ∀ k : Fin n, Nat.dist k.val center ≤ inner → k ∈ Icc left right)
    (hNashLabels : ∀ k : Fin n, Nat.dist k.val center ≤ nash → k ∈ Icc left right)
    {meshLo meshHi rigidity meshConstant rigidityConstant growth rateConstant leakage ε : ℝ}
    (hMeshLo : 0 < meshLo) (hMeshHi : 0 < meshHi) (hRigid : 0 ≤ rigidity)
    (hMeshC : 0 ≤ meshConstant) (hRigidC : 0 ≤ rigidityConstant) (hGrowth : 1 ≤ growth)
    (hLeak : 0 ≤ leakage) (hRateC : 0 ≤ rateConstant) (hε : 0 < ε)
    (hMeshN : meshHi ≤ meshConstant/(n:ℝ)) (hRigidN : rigidity ≤ rigidityConstant*growth/(n:ℝ))
    (hLeakN : 8*leakage ≤ ((n:ℝ)⁻¹)^2) (hRate : (n:ℝ)⁻¹/meshLo^2 ≤ rateConstant*(n:ℝ))
    (hRigidPath : ∀ u ∈ Icc a b, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
      |z u i-reference u i| ≤ rigidity)
    (hSpacing : ∀ u ∈ Icc a b, ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight →
      j.val ∈ Icc outerLeft outerRight →
      meshLo*(Nat.dist i.val j.val:ℝ) ≤ |reference u i-reference u j| ∧
        |reference u i-reference u j| ≤ meshHi*(Nat.dist i.val j.val:ℝ))
    (steps : ℕ) (hSteps : 2 ≤ ε*((steps+1:ℕ):ℝ))
    {κ : Type*} (small shortSpeed corridorSpeed : κ → ℕ) (threshold : κ → ℝ)
    (elapsedWindow : κ → Set ℝ)
    (hMask : ∀ k, 0 < small k ∧ small k ≤ large ∧ small k ≤ corridorSpeed k ∧ 2*shortSpeed k ≤ corridorSpeed k ∧
      4*rigidity ≤ meshLo*(small k:ℝ))
    (hWindow : ∀ k elapsed, elapsed ∈ elapsedWindow k →
      1 ≤ (n:ℝ)*elapsed ∧ (n:ℝ)*elapsed ≤ (small k:ℝ) ∧
        (4*((steps+1:ℕ):ℝ)*((corridorSpeed k+1:ℕ):ℝ)) ≤ threshold k*((n:ℝ)*elapsed) ∧
        (16*(n:ℝ)⁻¹/(meshLo^2*(small k:ℝ)))*elapsed ≤ (n:ℝ)^(-ε)) :
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val large (n:ℝ)⁻¹ x)
    let V (k : κ) := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val (small k) (n:ℝ)⁻¹ x)
    let peak := (33+80*(meshConstant+2*rigidityConstant)^2)*growth^2
    let C := 4*rateConstant*(4*((steps+1:ℕ):ℝ))^2
    let tail := 2*(1+2*Real.exp 1+Real.exp 1*C)
    ShortRangeDirectedTailOn a b large center core largeSpeed leakage U →
    (∀ k, ShortRangeDirectedTailOn a b (small k) center core (shortSpeed k) ((n:ℝ)^(-(2:ℝ))) (V k)) →
    (∀ s t : ℝ, (s,t) ∈ shortRangeTimeTriangle a b → s < t → t-s ≤ 1 → (n:ℝ)*(t-s) ≤ (large:ℝ) →
      ∀ i j : Fin n, Nat.dist i.val center ≤ focus ∨ Nat.dist j.val center ≤ focus →
        U s t i j ≤ peak/((n:ℝ)*(t-s))) ∧
    (∀ k s t, (s,t) ∈ shortRangeTimeTriangle a b → t-s ∈ elapsedWindow k →
      ∀ i j : Fin n, Nat.dist i.val center ≤ focus ∨ Nat.dist j.val center ≤ focus →
        threshold k*((n:ℝ)*(t-s)) < (Nat.dist i.val j.val:ℝ) →
        U s t i j ≤ tail*((n:ℝ)*(t-s))/(Nat.dist i.val j.val:ℝ)^2) := by
  intro U V peak C tail hLargeTail hSmallTail
  have hInnerCore : inner ≤ core := (show inner ≤ nash by omega).trans hNash
  have hRoom (i : Fin n) (hi : Nat.dist i.val center ≤ nash) :
      outerLeft+large ≤ i.val ∧ i.val+large ≤ outerRight := by
    have hr := hNashLabels i hi
    exact ⟨hLeft.trans hr.1,(Nat.add_le_add_right hr.2 large).trans hRight⟩
  have hLeakSq : leakage ≤ ((n:ℝ)⁻¹)^2 := by
    exact (le_mul_of_one_le_left hLeak (by norm_num : (1:ℝ) ≤ 8)).trans hLeakN
  constructor
  · intro s t hst hTime hTime₁ hWidth
    exact shortRange_actual_cutoff_peak x hx z reference hZ hCont hOrder
      left.val right.val large center focus inner nash core largeSpeed outerLeft outerRight hLarge
      hFocus hInner hNash hOuter hRoom hMeshHi hRigid hMeshC hRigidC hGrowth hLeak hMeshN hRigidN hLeakN
      hRigidPath (fun u hu i j hi hj => (hSpacing u hu i j hi hj).2) hst hTime hTime₁ hWidth
      (hLargeTail.entry_le_of_subwindow hst hWidth)
  · intro k s t hst ht
    obtain ⟨hTime,hWidth,hMargin,hMass⟩ := hWindow k (t-s) ht
    obtain ⟨hSmall,hLarge',hCorridorSmall,hCorridor,hError⟩ := hMask k
    have hWidth' : (n:ℝ)*(t-s) ≤ (large:ℝ) := hWidth.trans (by exact_mod_cast hLarge')
    exact shortRange_actual_cutoff_far x hx z reference hZ hCont hOrder left right (small k) large center
      focus inner core (shortSpeed k) largeSpeed (corridorSpeed k) outerLeft outerRight hSmall hLarge'
      hCorridorSmall hCorridor hFocus hInnerCore hLeft hRight hInnerLabels hMeshLo hRateC hε hLeakSq hRate hError
      hRigidPath (fun u hu i j hi hj => (hSpacing u hu i j hi hj).1) steps hSteps hst hTime hMargin hMass
      (hLargeTail s t hst hWidth') ((hSmallTail k).entry_le_of_subwindow hst hWidth)

end LevyProbe
