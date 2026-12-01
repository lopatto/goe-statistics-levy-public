module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial scale guards for the short-cutoff selection in LSY Lemma 4.5. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

private theorem eventually_const_mul_nat_rpow_le (C : ℝ) {p q : ℝ} (h : p < q) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^p ≤ (n:ℝ)^q := by
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPow := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp hCast).eventually (eventually_ge_atTop C)
  filter_upwards [hPow,eventually_ge_atTop (1:ℕ)] with n hn h₁
  have hN : 0 < (n:ℝ) := by exact_mod_cast (zero_lt_one.trans_le h₁)
  change C ≤ (n:ℝ)^(q-p) at hn
  have hMul := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hN.le p)
  rwa [← Real.rpow_add hN, sub_add_cancel] at hMul

private theorem le_two_mul_nat_ceil {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  have h := Nat.ceil_lt_add_one (zero_le_one.trans hx)
  linarith only [h,hx]

private theorem half_le_nat_floor {x : ℝ} (hx : 2 ≤ x) : x/2 ≤ (⌊x⌋₊:ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith only [h,hx]

/-- A fixed Duhamel order makes the factorial remainder fit any fixed
power threshold. -/
theorem exists_shortRangeDuhamel_powerSteps {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∃ steps : ℕ, D ≤ ε*((steps+1:ℕ):ℝ) := by
  obtain ⟨steps,hSteps⟩ := exists_nat_gt (D/ε)
  refine ⟨steps,?_⟩
  have hNext : (steps:ℝ) ≤ ((steps+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ steps
  have h := (div_le_iff₀ hε).mp (hSteps.le.trans hNext)
  simpa only [mul_comm] using h

/-- Any fixed profile constant can be absorbed into a positive power
of the particle count. -/
theorem eventually_shortRangeConstant_le_nat_rpow (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ)^ε := by
  simpa only [Real.rpow_zero,mul_one] using eventually_const_mul_nat_rpow_le C hε

/-- `universalityperturbation2`: strict margins between the power
exponents give the actual integer cutoff, distance, and short-duration
guards. The guard works simultaneously for all eligible elapsed times
and label distances. -/
theorem eventually_shortRangeDuhamel_power_guards
    {ζ η ωLarge ωTime ε γ timeConstant rateConstant : ℝ} (steps : ℕ)
    (hζ : 0 ≤ ζ) (hη : 0 ≤ η) (hMin : η < ωLarge)
    (hTime : ωTime+ε < ωLarge) (hDistance : ζ+η < γ) (hMass : ζ+ε < γ)
    (hRateC : 0 ≤ rateConstant) :
    ∀ᶠ n : ℕ in atTop,
      let minimum := ⌈(n:ℝ)^η⌉₊
      let large := ⌊(n:ℝ)^ωLarge⌋₊
      let speed := ⌈(n:ℝ)^ζ⌉₊
      0 < minimum ∧ minimum ≤ large ∧ 0 < speed ∧
      ∀ (elapsed mass : ℝ) (distance : ℕ),
        0 ≤ elapsed → 0 ≤ mass → elapsed ≤ timeConstant*(n:ℝ)^ωTime →
        mass ≤ rateConstant*elapsed → (n:ℝ)^γ*max 1 elapsed ≤ (distance:ℝ) →
        32*(steps+1)*speed*minimum ≤ distance ∧
          mass ≤ (n:ℝ)^(-ε)*(large:ℝ) ∧
          mass*(32*((steps+1:ℕ):ℝ)*(speed:ℝ)) ≤ (n:ℝ)^(-ε)*(distance:ℝ) := by
  let q : ℝ := (steps+1:ℕ)
  have hT : ωTime < ωLarge-ε := by linarith only [hTime]
  have hM : ζ < γ-ε := by linarith only [hMass]
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_const_mul_nat_rpow_le 4 hMin,
    eventually_const_mul_nat_rpow_le (2*rateConstant*timeConstant) hT,
    eventually_const_mul_nat_rpow_le (128*q) hDistance,
    eventually_const_mul_nat_rpow_le (64*q*rateConstant) hM] with n hn hBox hTimePow hDistPow hMassPow
  let N : ℝ := n
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  let minimum := ⌈N^η⌉₊
  let large := ⌊N^ωLarge⌋₊
  let speed := ⌈N^ζ⌉₊
  have hη₁ : 1 ≤ N^η := by rw [← Real.rpow_zero N]; exact Real.rpow_le_rpow_of_exponent_le hN₁ hη
  have hζ₁ : 1 ≤ N^ζ := by rw [← Real.rpow_zero N]; exact Real.rpow_le_rpow_of_exponent_le hN₁ hζ
  have hMinimum : 0 < minimum := Nat.ceil_pos.mpr (zero_lt_one.trans_le hη₁)
  have hSpeed : 0 < speed := Nat.ceil_pos.mpr (zero_lt_one.trans_le hζ₁)
  have hMinU : (minimum:ℝ) ≤ 2*N^η := le_two_mul_nat_ceil hη₁
  have hSpeedU : (speed:ℝ) ≤ 2*N^ζ := le_two_mul_nat_ceil hζ₁
  have hLargeL : N^ωLarge/2 ≤ (large:ℝ) := half_le_nat_floor (by change 4*N^η ≤ N^ωLarge at hBox; linarith only [hBox,hη₁])
  have hMinLarge : minimum ≤ large := by
    have h : (minimum:ℝ) ≤ (large:ℝ) := by
      change 4*N^η ≤ N^ωLarge at hBox
      linarith only [hMinU,hLargeL,hBox]
    exact_mod_cast h
  refine ⟨hMinimum,hMinLarge,hSpeed,?_⟩
  intro elapsed mass distance hElapsed hMass₀ hElapsedBound hMassBound hDist
  change N^γ*max 1 elapsed ≤ (distance:ℝ) at hDist
  have hD₁ : N^γ ≤ (distance:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (le_max_left 1 elapsed) (Real.rpow_nonneg hN.le γ)
    rw [mul_one] at h
    exact h.trans hDist
  have hD₂ : N^γ*elapsed ≤ (distance:ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 elapsed) (Real.rpow_nonneg hN.le γ)).trans hDist
  have hGuard : 32*(steps+1)*speed*minimum ≤ distance := by
    have hR : 32*q*(speed:ℝ)*(minimum:ℝ) ≤ (distance:ℝ) := calc
      _ ≤ 32*q*(2*N^ζ)*(2*N^η) := by
        gcongr
      _ = 128*q*N^(ζ+η) := by rw [Real.rpow_add hN]; ring
      _ ≤ N^γ := hDistPow
      _ ≤ _ := hD₁
    dsimp only [q] at hR
    exact_mod_cast hR
  have hLargeMass : mass ≤ N^(-ε)*(large:ℝ) := calc
    _ ≤ rateConstant*(timeConstant*N^ωTime) :=
      hMassBound.trans (mul_le_mul_of_nonneg_left hElapsedBound hRateC)
    _ ≤ N^(ωLarge-ε)/2 := by
      change (2*rateConstant*timeConstant)*N^ωTime ≤ N^(ωLarge-ε) at hTimePow
      linarith only [hTimePow]
    _ = N^(-ε)*(N^ωLarge/2) := by rw [show ωLarge-ε = -ε+ωLarge by ring,Real.rpow_add hN]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLargeL (Real.rpow_nonneg hN.le _)
  have hDistanceMass : mass*(32*q*(speed:ℝ)) ≤ N^(-ε)*(distance:ℝ) := calc
    _ ≤ (rateConstant*elapsed)*(32*q*(2*N^ζ)) := by gcongr
    _ = (64*q*rateConstant*N^ζ)*elapsed := by ring
    _ ≤ N^(γ-ε)*elapsed := mul_le_mul_of_nonneg_right hMassPow hElapsed
    _ = N^(-ε)*(N^γ*elapsed) := by rw [show γ-ε = -ε+γ by ring,Real.rpow_add hN]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD₂ (Real.rpow_nonneg hN.le _)
  exact ⟨hGuard,hLargeMass,hDistanceMass⟩

end LevyProbe
