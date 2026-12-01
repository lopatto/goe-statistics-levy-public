module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer cut placement and the short-time reduction of the Duhamel error. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- `universalityperturbation2`: place a fixed number of evenly spaced
integer cuts. The leftover width after removing the finite-speed radius
is bounded below by a fixed fraction of the full label distance. -/
theorem exists_shortRangeDuhamelCutStep (steps distance radius : ℕ)
    (hMargin : 4*(steps+1)*(radius+1) ≤ distance) :
    ∃ step : ℕ, radius < step ∧ (steps+1)*step ≤ distance ∧
      (distance:ℝ) ≤ 4*((steps+1 : ℕ):ℝ)*((step-radius : ℕ):ℝ) := by
  let q := steps+1
  let step := distance/q
  have hq : 0 < q := by dsimp only [q]; omega
  have hMod := Nat.mod_lt distance hq
  have hEq : distance%q+q*step=distance := Nat.mod_add_div distance q
  have hRoom : q*step ≤ distance := Nat.mul_div_le distance q
  have hDist : distance < q*(step+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hUpper : q*(radius+1) ≤ distance := by
    dsimp only [q] at *
    rw [Nat.mul_assoc] at hMargin
    omega
  have hStep : radius < step := by
    by_contra h
    have hs : step ≤ radius := le_of_not_gt h
    exact hUpper.not_gt (hDist.trans_le (Nat.mul_le_mul_left q (Nat.add_le_add_right hs 1)))
  refine ⟨step,hStep,hRoom,?_⟩
  change (distance:ℝ) ≤ 4*(q:ℝ)*((step-radius:ℕ):ℝ)
  have hD : (distance:ℝ) < (q:ℝ)*((step:ℝ)+1) := by exact_mod_cast hDist
  have hW : 4*(q:ℝ)*((radius:ℝ)+1) ≤ (distance:ℝ) := by
    change 4*((steps+1 : ℕ):ℝ)*((radius:ℝ)+1) ≤ (distance:ℝ)
    exact_mod_cast hMargin
  rw [Nat.cast_sub hStep.le]
  nlinarith only [hD,hW,show 0 ≤ (distance:ℝ) by positivity]

/-- The inverse-square cost at the crossing separation is at most a
fixed multiple of the inverse-square cost at the full label distance. -/
theorem shortRangeDuhamel_gap_le_of_cutStep {scale mesh distance width factor : ℝ}
    (hScale : 0 ≤ scale) (hMesh : 0 < mesh) (hD : 0 < distance) (hFactor : 0 < factor)
    (hWidth : distance ≤ factor*width) :
    scale*(4/mesh^2)*(width^2)⁻¹ ≤ scale*(4/mesh^2)*(factor^2)/(distance^2) := by
  have hSpan : distance/factor ≤ width := (div_le_iff₀ hFactor).mpr (by simpa only [mul_comm] using hWidth)
  have hQuot : 0 < distance/factor := div_pos hD hFactor
  have hW : 0 < width := hQuot.trans_le hSpan
  have hSq := (sq_le_sq₀ hQuot.le hW.le).mpr hSpan
  have hInv := (inv_le_inv₀ (sq_pos_of_pos hW) (sq_pos_of_pos hQuot)).mpr hSq
  refine (mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ scale*(4/mesh^2))).trans_eq ?_
  simp only [div_eq_mul_inv,pow_two,mul_inv,inv_inv]
  ring

/-- `universalityperturbation2`: the factorial remainder is smaller than
any prescribed power once the elapsed tail mass is a negative power. -/
theorem shortRangeDuhamel_remainder_le_power {N ε D mass : ℝ} (hN : 1 ≤ N) (hMass : 0 ≤ mass)
    (hTime : mass ≤ N^(-ε)) (m : ℕ) (hOrder : D ≤ ε*(m:ℝ)) :
    mass^m/(m.factorial:ℝ) ≤ N^(-D) := by
  have hFact : (1:ℝ) ≤ (m.factorial:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
  calc
    _ ≤ mass^m := div_le_self (pow_nonneg hMass _) hFact
    _ ≤ (N^(-ε))^m := pow_le_pow_left₀ hMass hTime _
    _ = N^(-(ε*(m:ℝ))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hN), neg_mul]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hOrder)

/-- For a bounded elapsed tail mass, the integrated expansion has just
the crossing rate times time and the two small errors. -/
theorem shortRangeDuhamel_reduce_short_time {time rate gap leakage remainder δ : ℝ}
    (hT : 0 ≤ time) (hR : 0 ≤ rate) (hGap : 0 ≤ gap) (hLeak : 0 ≤ leakage)
    (hTime : rate*time ≤ 1) (hLeakage : leakage ≤ δ) (hRem : remainder ≤ δ) :
    (leakage+(leakage*rate+gap)*time)*Real.exp (rate*time) + remainder ≤
      (1+2*Real.exp 1)*δ + Real.exp 1*gap*time := by
  have hProd := mul_le_mul_of_nonneg_left hTime hLeak
  have hA : leakage+(leakage*rate+gap)*time ≤ 2*δ+gap*time := by nlinarith only [hProd,hLeakage]
  have hAp : 0 ≤ leakage+(leakage*rate+gap)*time := by positivity
  have hBig := add_le_add (mul_le_mul hA (Real.exp_le_exp.mpr hTime) (Real.exp_pos _).le
    (hAp.trans hA)) hRem
  exact hBig.trans_eq (by ring)

end LevyProbe
