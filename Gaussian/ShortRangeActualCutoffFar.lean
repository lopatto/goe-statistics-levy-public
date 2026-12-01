module

public import Gaussian.ShortRangeCenteredTailGeometry
public import Gaussian.ShortRangeDuhamelProfileBound
public import Gaussian.ShortRangeParticleKernelMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual selected large-cutoff kernel far bound from directed finite speed. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Set
open scoped Matrix

namespace LevyProbe

/-- LSY (4.54) for the actual selected large-cutoff kernel, using
directed tails for both the large and auxiliary small masks. The
short-cutoff event is used only across the corridor between the
observed ranks. Entries between one focus rank and an exterior rank
are controlled directly by the large-cutoff event. -/
theorem shortRange_actual_cutoff_far
    {n : ℕ} {a b : ℝ} (x : ShortRangeParticlePath n a b)
    (hx : x ∈ shortRangeDistinctParticlePaths n a b)
    (z reference : ℝ → Fin n → ℝ) (hZ : ∀ u : Icc a b, z u.val = x u)
    (hCont : ∀ i, ContinuousOn (fun u => z u i) (Icc a b))
    (hOrder : ∀ u ∈ Icc a b, StrictMono (z u))
    (left right : Fin n) (small large center focus inner core shortSpeed largeSpeed
      corridorSpeed outerLeft outerRight : ℕ)
    (hSmall : 0 < small) (hLarge : small ≤ large) (hCorridorSmall : small ≤ corridorSpeed)
    (hCorridor : 2*shortSpeed ≤ corridorSpeed)
    (hFocus : focus+2*largeSpeed ≤ inner) (hInner : inner ≤ core)
    (hLeft : outerLeft+large ≤ left.val) (hRight : right.val+large ≤ outerRight)
    (hInnerLabels : ∀ k : Fin n, Nat.dist k.val center ≤ inner → k ∈ Icc left right)
    {mesh rigidity rateConstant ε threshold leakage : ℝ} (hMesh : 0 < mesh) (hRateC : 0 ≤ rateConstant)
    (hε : 0 < ε) (hLeak : leakage ≤ ((n:ℝ)⁻¹)^2)
    (hRate : (n:ℝ)⁻¹/mesh^2 ≤ rateConstant*(n:ℝ)) (hError : 4*rigidity ≤ mesh*(small:ℝ))
    (hReference : ∀ u ∈ Icc a b, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight →
      |z u i-reference u i| ≤ rigidity)
    (hSpacing : ∀ u ∈ Icc a b, ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight →
      j.val ∈ Icc outerLeft outerRight → mesh*(Nat.dist i.val j.val : ℝ) ≤ |reference u i-reference u j|)
    (steps : ℕ) (hSteps : 2 ≤ ε*((steps+1:ℕ):ℝ))
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b)
    (hTime : 1 ≤ (n:ℝ)*(t-s))
    (hMargin : 4*((steps+1:ℕ):ℝ)*((corridorSpeed+1:ℕ):ℝ) ≤ threshold*((n:ℝ)*(t-s)))
    (hMass : (16*(n:ℝ)⁻¹/(mesh^2*(small:ℝ)))*(t-s) ≤ (n:ℝ)^(-ε)) :
    let V := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val large (n:ℝ)⁻¹ x)
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left.val right.val small (n:ℝ)⁻¹ x)
    (∀ i j : Fin n,
      ((Nat.dist j.val center ≤ core ∧ 2*largeSpeed < Nat.dist j.val i.val) ∨
        (Nat.dist i.val center ≤ core ∧ 2*largeSpeed < Nat.dist j.val i.val) ∨
        (core < Nat.dist j.val center ∧ core < Nat.dist i.val center ∧
          ((j.val ≤ center ∧ center ≤ i.val) ∨ (i.val ≤ center ∧ center ≤ j.val)))) →
      V s t i j ≤ leakage) →
    (∀ p ∈ shortRangeTimeTriangle s t, ∀ i j : Fin n,
      ((Nat.dist j.val center ≤ core ∧ 2*shortSpeed < Nat.dist j.val i.val) ∨
        (Nat.dist i.val center ≤ core ∧ 2*shortSpeed < Nat.dist j.val i.val) ∨
        (core < Nat.dist j.val center ∧ core < Nat.dist i.val center ∧
          ((j.val ≤ center ∧ center ≤ i.val) ∨ (i.val ≤ center ∧ center ≤ j.val)))) →
      U p.1 p.2 i j ≤ (n:ℝ)^(-(2:ℝ))) →
    let C := 4*rateConstant*(4*((steps+1:ℕ):ℝ))^2
    ∀ i j : Fin n, Nat.dist i.val center ≤ focus ∨ Nat.dist j.val center ≤ focus →
      threshold*((n:ℝ)*(t-s)) < (Nat.dist i.val j.val : ℝ) →
      V s t i j ≤ 2*(1+2*Real.exp 1+Real.exp 1*C)*((n:ℝ)*(t-s))/(Nat.dist i.val j.val:ℝ)^2 := by
  intro V U hLargeTail hShortTail C i j hF hd
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hNonneg := inv_nonneg.mpr hn.le
  have hU : ShortRangeKernelOn (fun u => shortRangeIndexRate left.val right.val small (n:ℝ)⁻¹ (z u)) a b U :=
    shortRangeParticleKernel_spec left.val right.val small (n:ℝ)⁻¹ hx z hZ
  have hV : ShortRangeKernelOn (fun u => shortRangeIndexRate left.val right.val large (n:ℝ)⁻¹ (z u)) a b V :=
    shortRangeParticleKernel_spec left.val right.val large (n:ℝ)⁻¹ hx z hZ
  let distance := Nat.dist i.val j.val
  have hNatMargin : 4*(steps+1)*(corridorSpeed+1) ≤ distance := by
    have hh := hMargin.trans hd.le
    exact_mod_cast hh
  have hDist : 0 < (distance:ℝ) := by
    have hh : 0 < distance := (by positivity : 0 < 4*(steps+1)*(corridorSpeed+1)).trans_le hNatMargin
    exact_mod_cast hh
  let K := 1+2*Real.exp 1+Real.exp 1*C
  have hC₀ : 0 ≤ C := by unfold C; positivity
  have hK : 1 ≤ K := by
    unfold K
    have hExp := Real.exp_pos (1:ℝ)
    linarith only [hExp,mul_nonneg hExp.le hC₀]
  by_cases hBoth : Nat.dist i.val center ≤ inner ∧ Nat.dist j.val center ≤ inner
  · obtain ⟨hi,hj⟩ := hBoth
    have hRaw := ShortRangeKernelOn.abs_entry_le_of_masked_classical_crossing_inverse_square left right
      hSmall hLarge hLeft hRight hNonneg hMesh hRateC hε hRate hError hCont hOrder hReference hSpacing
      hU hV i j (hInnerLabels i hi) (hInnerLabels j hj) steps corridorSpeed hCorridorSmall hSteps hNatMargin hst hMass
      (fun p hp l hl r hr hlr hDist k m hSide => by
        have hL := (shortRange_dist_center_le_of_mem_uIcc hl hi hj).trans hInner
        have hR := (shortRange_dist_center_le_of_mem_uIcc hr hi hj).trans hInner
        have hCase := shortRange_centered_tail_case_of_straddling hL hR hlr
          (hCorridor.trans_lt hDist) hSide
        have ph : p ∈ shortRangeTimeTriangle a b :=
          ⟨hst.1.trans hp.1,hp.2.1,hp.2.2.trans hst.2.2⟩
        have hp₀ : p.1 ∈ Icc a b := ⟨ph.1,ph.2.1.trans ph.2.2⟩
        rw [abs_of_nonneg (hU.nonneg
          (fun u _ => shortRangeIndexRate_comm left.val right.val small (n:ℝ)⁻¹ (z u))
          (fun u _ => shortRangeIndexRate_nonneg left.val right.val small hNonneg (z u)) hp₀ ph.2 k m)]
        exact hShortTail p hp k m hCase)
    refine (le_abs_self _).trans (hRaw.trans ?_)
    dsimp only [K,C,distance] at hK
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left hTime (zero_le_one.trans hK)]
  · have hOut : V s t i j ≤ leakage := by
      rcases hF with hi | hj
      · have hj := lt_of_not_ge (fun hj => hBoth ⟨hi.trans (by omega),hj⟩)
        have hFar := shortRange_centered_dist_lt_of_le_of_lt hFocus hi hj
        rw [Nat.dist_comm i.val j.val] at hFar
        exact hLargeTail i j (shortRange_centered_tail_case_of_one_inner hFar (Or.inl (hi.trans (by omega))))
      · have hi := lt_of_not_ge (fun hi => hBoth ⟨hi,hj.trans (by omega)⟩)
        have hFar := shortRange_centered_dist_lt_of_le_of_lt hFocus hj hi
        exact hLargeTail i j (shortRange_centered_tail_case_of_one_inner hFar (Or.inr (hj.trans (by omega))))
    have hD : (distance:ℝ) ≤ (n:ℝ) := by
      have hd' : distance ≤ n := by
        unfold distance Nat.dist
        have := i.isLt
        have := j.isLt
        omega
      exact_mod_cast hd'
    have hSq : ((n:ℝ)⁻¹)^2 ≤ ((distance:ℝ)^2)⁻¹ := by
      rw [inv_pow]
      exact (inv_le_inv₀ (sq_pos_of_pos hn) (sq_pos_of_pos hDist)).mpr ((sq_le_sq₀ hDist.le hn.le).mpr hD)
    refine hOut.trans (hLeak.trans (hSq.trans ?_))
    change ((distance:ℝ)^2)⁻¹ ≤ 2*K*((n:ℝ)*(t-s))/(distance:ℝ)^2
    rw [← one_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hm := mul_le_mul hK hTime zero_le_one (zero_le_one.trans hK)
    nlinarith only [hm]

end LevyProbe
