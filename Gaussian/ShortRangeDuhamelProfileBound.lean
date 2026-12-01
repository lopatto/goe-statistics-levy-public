module

public import Gaussian.ShortRangeDuhamelScales
public import Gaussian.ShortRangeMaskedClassicalDuhamel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite-size inverse-square profile produced by the short-time expansion. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped Matrix

namespace LevyProbe

/-- `universalityperturbation2`: the negligible leakage and remainder
fit into the microscopic unit in the inverse-square kernel profile. -/
theorem shortRangeDuhamel_reduce_to_inverse_square {N time rate gap leakage distance C ε : ℝ}
    (hN : 1 ≤ N) (hTime : 0 ≤ time) (hRate : 0 ≤ rate) (hGap : 0 ≤ gap) (hLeak : 0 ≤ leakage)
    (hDist : 0 < distance) (hDistN : distance ≤ N) (hC : 0 ≤ C) (hε : 0 < ε)
    (hMass : rate*time ≤ N^(-ε)) (hLeakage : leakage ≤ N^(-(2:ℝ)))
    (hGapProfile : gap ≤ C*N/distance^2) (m : ℕ) (hOrder : 2 ≤ ε*(m:ℝ)) :
    (leakage+(leakage*rate+gap)*time)*Real.exp (rate*time) + (rate*time)^m/(m.factorial:ℝ) ≤
      (1+2*Real.exp 1+Real.exp 1*C)*(N*time+1)/distance^2 := by
  let E := Real.exp (1:ℝ)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hRT : rate*time ≤ 1 := hMass.trans (by
    rw [← Real.rpow_zero N]
    exact Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr hε.le))
  have hRem := shortRangeDuhamel_remainder_le_power hN (mul_nonneg hRate hTime) hMass m hOrder
  have hReduce := shortRangeDuhamel_reduce_short_time hTime hRate hGap hLeak hRT hLeakage hRem
  have hTiny : N^(-(2:ℝ)) ≤ (distance^2)⁻¹ := by
    rw [Real.rpow_neg hN₀.le, show N^(2:ℝ) = N^2 from Real.rpow_natCast N 2]
    exact (inv_le_inv₀ (sq_pos_of_pos hN₀) (sq_pos_of_pos hDist)).mpr
      ((sq_le_sq₀ hDist.le hN₀.le).mpr hDistN)
  have hLeak' := mul_le_mul_of_nonneg_left hTiny (by dsimp only [E]; positivity : 0 ≤ 1+2*E)
  have hGap' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGapProfile (Real.exp_pos 1).le) hTime
  refine hReduce.trans ((add_le_add hLeak' hGap').trans ?_)
  simp only [div_eq_mul_inv]
  have hA : 0 ≤ (1+2*E)*(N*time)*(distance^2)⁻¹ := by dsimp only [E]; positivity
  have hB : 0 ≤ E*C*(distance^2)⁻¹ := by dsimp only [E]; positivity
  change (1+2*E)*(distance^2)⁻¹+E*(C*N*(distance^2)⁻¹)*time ≤
    (1+2*E+E*C)*(N*time+1)*(distance^2)⁻¹
  nlinarith only [hA,hB]

/-- `universalityperturbation2`: the actual large-cutoff kernel obeys
the inverse-square estimate in LSY v4 (4.54) whenever the short-cutoff
straddling tails hold on the observation window and the scale inequalities
are satisfied. The spacing input is the lower classical spacing in the
wider bulk. -/
theorem ShortRangeKernelOn.abs_entry_le_of_masked_classical_crossing_inverse_square {n : ℕ} {a b : ℝ}
    {z reference : ℝ → Fin n → ℝ} (bulkLeft bulkRight : Fin n)
    {small large outerLeft outerRight : ℕ} {scale mesh rigidity rateConstant ε : ℝ}
    (hSmall : 0 < small) (hCutoffs : small ≤ large)
    (hOuterLeft : outerLeft+large ≤ bulkLeft.val) (hOuterRight : bulkRight.val+large ≤ outerRight)
    (hScale : 0 ≤ scale) (hMesh : 0 < mesh) (hC : 0 ≤ rateConstant) (hε : 0 < ε)
    (hRateScale : scale/mesh^2 ≤ rateConstant*(n:ℝ)) (hError : 4*rigidity ≤ mesh*(small:ℝ))
    (hZ : ∀ i, ContinuousOn (fun t => z t i) (Icc a b)) (hOrder : ∀ t ∈ Icc a b, StrictMono (z t))
    (hRigid : ∀ t ∈ Icc a b, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |z t i-reference t i| ≤ rigidity)
    (hSpacing : ∀ t ∈ Icc a b, ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight →
      j.val ∈ Icc outerLeft outerRight → mesh*(Nat.dist i.val j.val : ℝ) ≤ |reference t i-reference t j|)
    {U V : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn (fun t => shortRangeIndexRate bulkLeft.val bulkRight.val small scale (z t)) a b U)
    (hV : ShortRangeKernelOn (fun t => shortRangeIndexRate bulkLeft.val bulkRight.val large scale (z t)) a b V)
    (source target : Fin n) (hSource : source ∈ Icc bulkLeft bulkRight) (hTarget : target ∈ Icc bulkLeft bulkRight)
    (steps speedRadius : ℕ) (hRadius : small ≤ speedRadius) (hSteps : 2 ≤ ε*((steps+1:ℕ):ℝ))
    (hMargin : 4*(steps+1)*(speedRadius+1) ≤ Nat.dist source.val target.val)
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b)
    (hMass : (16*scale/(mesh^2*(small:ℝ)))*(t-s) ≤ (n:ℝ)^(-ε))
    (hCross : ∀ p ∈ shortRangeTimeTriangle s t, ∀ l ∈ uIcc source target, ∀ r ∈ uIcc source target,
      l ≤ r → speedRadius < Nat.dist l.val r.val → ∀ i j : Fin n,
        (i ≤ l ∧ r ≤ j) ∨ (r ≤ i ∧ j ≤ l) → |U p.1 p.2 i j| ≤ (n:ℝ)^(-(2:ℝ))) :
    let factor := 4*((steps+1:ℕ):ℝ)
    let C := 4*rateConstant*factor^2
    |V s t source target| ≤ (1+2*Real.exp 1+Real.exp 1*C)*((n:ℝ)*(t-s)+1)/(Nat.dist source.val target.val:ℝ)^2 := by
  let distance := Nat.dist source.val target.val
  let factor := 4*((steps+1:ℕ):ℝ)
  let C := 4*rateConstant*factor^2
  have hn : 1 ≤ (n:ℝ) := by
    have hn' : 1 ≤ n := by have := source.isLt; omega
    exact_mod_cast hn'
  have hd : 0 < (distance:ℝ) := by
    have hDistNat : 0 < distance := (by positivity : 0 < 4*(steps+1)*(speedRadius+1)).trans_le hMargin
    exact_mod_cast hDistNat
  have hdn : (distance:ℝ) ≤ (n:ℝ) := by
    have hd' : distance ≤ n := by
      have h₁ := source.isLt
      have h₂ := target.isLt
      dsimp only [distance,Nat.dist]
      omega
    exact_mod_cast hd'
  obtain ⟨step,hStep,hRoom,hWidth⟩ := exists_shortRangeDuhamelCutStep steps distance speedRadius hMargin
  let w : ℝ := (step:ℝ)-(speedRadius:ℝ)
  have hw : w = ((step-speedRadius:ℕ):ℝ) := by dsimp only [w]; rw [Nat.cast_sub hStep.le]
  have hFactor : 0 < factor := by dsimp only [factor]; positivity
  have hBuffer : factor*((speedRadius+1:ℕ):ℝ) ≤ (distance:ℝ) := by
    dsimp only [factor]
    exact_mod_cast hMargin
  have hWide : ((speedRadius+1:ℕ):ℝ) ≤ w := by
    apply (mul_le_mul_iff_right₀ hFactor).mp
    rw [hw]
    exact hBuffer.trans hWidth
  have hSmallW : (small:ℝ) ≤ w := (show (small:ℝ) ≤ ((speedRadius+1:ℕ):ℝ) by
    exact_mod_cast (hRadius.trans (Nat.le_succ speedRadius))).trans hWide
  have hSep := hError.trans (mul_le_mul_of_nonneg_left hSmallW hMesh.le)
  rw [hw] at hSep
  have hKernel := ShortRangeKernelOn.abs_entry_le_of_masked_classical_duhamel_crossings bulkLeft bulkRight
    hSmall hCutoffs hOuterLeft hOuterRight hScale hMesh (by positivity : 0 ≤ (n:ℝ)^(-(2:ℝ))) hError
    hZ hOrder hRigid hSpacing hU hV source target hSource hTarget steps step speedRadius hStep hRoom hSep hst hCross
  let gap := scale*(4/mesh^2)*(((step-speedRadius:ℕ):ℝ)^2)⁻¹
  have hGap : gap ≤ C*(n:ℝ)/(distance:ℝ)^2 := by
    calc
      _ ≤ scale*(4/mesh^2)*factor^2/(distance:ℝ)^2 := shortRangeDuhamel_gap_le_of_cutStep hScale hMesh hd hFactor hWidth
      _ = (4*(scale/mesh^2))*factor^2/(distance:ℝ)^2 := by ring
      _ ≤ (4*(rateConstant*(n:ℝ)))*factor^2/(distance:ℝ)^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRateScale (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by dsimp only [C]; ring
  exact hKernel.trans (shortRangeDuhamel_reduce_to_inverse_square hn (sub_nonneg.mpr hst.2.1)
    (by positivity) (by positivity) (by positivity) hd hdn (by positivity) hε hMass le_rfl hGap _ hSteps)

/-- `universalityperturbation2`: the actual large-cutoff kernel obeys
the inverse-square estimate in LSY v4 (4.54) whenever the short-cutoff
anchor tails hold on the observation window and the scale inequalities
are satisfied. The spacing input is the lower classical spacing in the
wider bulk. -/
theorem ShortRangeKernelOn.abs_entry_le_of_masked_classical_inverse_square {n : ℕ} {a b : ℝ}
    {z reference : ℝ → Fin n → ℝ} (bulkLeft bulkRight : Fin n)
    {small large outerLeft outerRight : ℕ} {scale mesh rigidity rateConstant ε : ℝ}
    (hSmall : 0 < small) (hCutoffs : small ≤ large)
    (hOuterLeft : outerLeft+large ≤ bulkLeft.val) (hOuterRight : bulkRight.val+large ≤ outerRight)
    (hScale : 0 ≤ scale) (hMesh : 0 < mesh) (hC : 0 ≤ rateConstant) (hε : 0 < ε)
    (hRateScale : scale/mesh^2 ≤ rateConstant*(n:ℝ)) (hError : 4*rigidity ≤ mesh*(small:ℝ))
    (hZ : ∀ i, ContinuousOn (fun t => z t i) (Icc a b)) (hOrder : ∀ t ∈ Icc a b, StrictMono (z t))
    (hRigid : ∀ t ∈ Icc a b, ∀ i : Fin n, i.val ∈ Icc outerLeft outerRight → |z t i-reference t i| ≤ rigidity)
    (hSpacing : ∀ t ∈ Icc a b, ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight →
      j.val ∈ Icc outerLeft outerRight → mesh*(Nat.dist i.val j.val : ℝ) ≤ |reference t i-reference t j|)
    {U V : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn (fun t => shortRangeIndexRate bulkLeft.val bulkRight.val small scale (z t)) a b U)
    (hV : ShortRangeKernelOn (fun t => shortRangeIndexRate bulkLeft.val bulkRight.val large scale (z t)) a b V)
    (source target : Fin n) (hSource : source ∈ Icc bulkLeft bulkRight) (hTarget : target ∈ Icc bulkLeft bulkRight)
    (steps speedRadius : ℕ) (hRadius : small ≤ speedRadius) (hSteps : 2 ≤ ε*((steps+1:ℕ):ℝ))
    (hMargin : 4*(steps+1)*(speedRadius+1) ≤ Nat.dist source.val target.val)
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b)
    (hMass : (16*scale/(mesh^2*(small:ℝ)))*(t-s) ≤ (n:ℝ)^(-ε))
    (hTail : ∀ p ∈ shortRangeTimeTriangle s t, ∀ k ∈ Icc bulkLeft bulkRight,
      ∀ j : Fin n, speedRadius-small < Nat.dist k.val j.val → U p.1 p.2 k j ≤ (n:ℝ)^(-(2:ℝ))) :
    let factor := 4*((steps+1:ℕ):ℝ)
    let C := 4*rateConstant*factor^2
    |V s t source target| ≤ (1+2*Real.exp 1+Real.exp 1*C)*((n:ℝ)*(t-s)+1)/(Nat.dist source.val target.val:ℝ)^2 := by
  have hWithin : uIcc source target ⊆ Icc bulkLeft bulkRight := uIcc_subset_Icc hSource hTarget
  refine ShortRangeKernelOn.abs_entry_le_of_masked_classical_crossing_inverse_square bulkLeft bulkRight
    hSmall hCutoffs hOuterLeft hOuterRight hScale hMesh hC hε hRateScale hError hZ hOrder hRigid hSpacing
    hU hV source target hSource hTarget steps speedRadius hRadius hSteps hMargin hst hMass ?_
  intro p hp l hl r hr hlr hFar i j hSide
  exact ShortRangeKernelOn.abs_entry_le_of_cutoff_anchor_tails bulkLeft bulkRight hScale hU
    ⟨hst.1.trans hp.1,hp.2.1.trans (hp.2.2.trans hst.2.2)⟩
    ⟨hp.2.1,hp.2.2.trans hst.2.2⟩ l r i j (hWithin hl) (hWithin hr) hlr hRadius hFar hSide
    (by positivity) (fun u hu k hk hSep => hTail (p.1,u) ⟨hp.1,hu.1,hu.2.trans hp.2.2⟩ k hk j hSep)

end LevyProbe
