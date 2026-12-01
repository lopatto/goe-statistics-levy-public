module

public import Gaussian.ShortRangeDuhamelPowerScales
public import Gaussian.ShortRangeFiniteSpeedTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical cutoff clocks and the error at the finite grid edges. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- The original elapsed-time window is inside the cutoff clock,
and a fixed positive physical grid margin leaves a negligible
cutoff-density mass outside the finite grid. -/
theorem eventually_shortRangeComparison_physical_cutoff_guards
    {ωTime ωCut Ctime densityCap cutoffLo cutoffHi endpointLo : ℝ}
    (hTimeCut : ωTime < ωCut) (hCut : ωCut < 1)
    (_hTimeC : 0 ≤ Ctime) (hDensityC : 0 ≤ densityCap)
    (hCutLo : 0 < cutoffLo) (hCutHi : 0 < cutoffHi) (hEndpoint : 0 < endpointLo)
    (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {time density cutoff R : ℝ},
      0 ≤ time → time ≤ Ctime*(n:ℝ)^(ωTime-1) →
      0 ≤ density → density ≤ densityCap →
      cutoffLo*(n:ℝ)^(ωCut-1) ≤ cutoff → cutoff ≤ cutoffHi*(n:ℝ)^(ωCut-1) →
      endpointLo ≤ R →
      0 < cutoff ∧ time ≤ cutoff ∧ density*time ≤ cutoff ∧
        Real.exp ((2*density*time-R)/cutoff) ≤ (n:ℝ)^(-D) := by
  have hA := eventually_shortRangeConstant_le_nat_rpow (max 1 densityCap*Ctime/cutoffLo) (sub_pos.mpr hTimeCut)
  have hB := eventually_shortRangeConstant_le_nat_rpow (4*densityCap*Ctime/endpointLo)
    (show 0 < 1-ωTime by linarith only [hTimeCut,hCut])
  have hExp := eventually_shortRange_exp_neg_rpow_le_nat_rpow
    (show 0 < endpointLo/(2*cutoffHi) by positivity) (sub_pos.mpr hCut) D
  filter_upwards [eventually_ge_atTop (1:ℕ),hA,hB,hExp] with n hn hA hB hExp
  intro time density cutoff R ht₀ ht hρ₀ hρ hCutoffLo hCutoffHi hR
  let N := (n:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (by omega : 0 < n)
  have hCutoff₀ := (mul_pos hCutLo (Real.rpow_pos_of_pos hN (ωCut-1))).trans_le hCutoffLo
  have hCap := le_max_right 1 densityCap
  have hClock : max 1 densityCap*time ≤ cutoff := by
    calc
      _ ≤ max 1 densityCap*(Ctime*N^(ωTime-1)) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (max 1 densityCap*Ctime)*N^(ωTime-1) := by ring
      _ ≤ (cutoffLo*N^(ωCut-ωTime))*N^(ωTime-1) :=
        mul_le_mul_of_nonneg_right (((div_le_iff₀ hCutLo).mp hA).trans_eq (mul_comm _ _))
          (Real.rpow_nonneg hN.le _)
      _ = cutoffLo*N^(ωCut-1) := by
        rw [mul_assoc,← Real.rpow_add hN,show ωCut-ωTime+(ωTime-1) = ωCut-1 by ring]
      _ ≤ cutoff := hCutoffLo
  refine ⟨hCutoff₀,?_,?_,?_⟩
  · have q := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) densityCap) ht₀
    rw [one_mul] at q
    exact q.trans hClock
  · exact (mul_le_mul_of_nonneg_right (hρ.trans hCap) ht₀).trans hClock
  have hAge : (4*density*time) ≤ endpointLo := by
    have hB' := (div_le_iff₀ hEndpoint).mp hB
    calc
      _ ≤ 4*densityCap*(Ctime*N^(ωTime-1)) := by gcongr
      _ = (4*densityCap*Ctime)*N^(ωTime-1) := by ring
      _ ≤ (N^(1-ωTime)*endpointLo)*N^(ωTime-1) :=
        mul_le_mul_of_nonneg_right hB' (Real.rpow_nonneg hN.le _)
      _ = _ := by
        rw [mul_comm (N^(1-ωTime)) endpointLo,mul_assoc,← Real.rpow_add hN,
          show 1-ωTime+(ωTime-1) = 0 by ring,Real.rpow_zero,mul_one]
  have hNum : 2*density*time-R ≤ -(endpointLo/2) := by linarith only [hAge,hR]
  have hUpper : (2*density*time-R)/cutoff ≤ -(endpointLo/(2*cutoffHi))*N^(1-ωCut) := by
    have hInv : (cutoffHi*N^(ωCut-1))⁻¹ ≤ cutoff⁻¹ :=
      (inv_le_inv₀ (mul_pos hCutHi (Real.rpow_pos_of_pos hN _)) hCutoff₀).mpr hCutoffHi
    calc
      _ ≤ -(endpointLo/2)/cutoff := div_le_div_of_nonneg_right hNum hCutoff₀.le
      _ ≤ -(endpointLo/2)*(cutoffHi*N^(ωCut-1))⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_left hInv (neg_nonpos.mpr (half_pos hEndpoint).le)
      _ = _ := by
        rw [mul_inv,← Real.rpow_neg hN.le,show -(ωCut-1) = 1-ωCut by ring]
        simp only [div_eq_mul_inv]
        ring
  exact (Real.exp_le_exp.mpr hUpper).trans hExp

end LevyProbe
