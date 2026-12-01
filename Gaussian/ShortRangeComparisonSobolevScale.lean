module

public import Gaussian.TruncatedCauchySpacetimeReplacement
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithmic local Sobolev coefficient on the original counting scale. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The local logarithmic Sobolev loss is absorbed by the same
arbitrarily small growth already used in the rigidity error. -/
theorem shortRangeComparison_sobolev_scale {n radius : ℕ} (hn : 1 ≤ n)
    (hRadius : radius+1 ≤ n) {η mesh rigidity meshConstant rigidConstant : ℝ}
    (hη : 0 < η) (hMesh : 0 ≤ mesh) (hRigid : 0 ≤ rigidity)
    (hMeshC : 0 ≤ meshConstant) (_hRigidC : 0 ≤ rigidConstant) :
    let N := (n:ℝ)
    let G := N^η
    let Klog := 1+(2+1/η)/Real.log 2
    mesh ≤ meshConstant/N → rigidity ≤ rigidConstant*G/N →
    16*((Nat.clog 2 (radius+1):ℕ):ℝ)^2*(mesh+2*rigidity)^2 ≤
      (16*Klog^2*(meshConstant+2*rigidConstant)^2)*G^4/N^2 := by
  intro N G Klog hMeshN hRigidN
  have hN : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hN₀ := zero_lt_one.trans_le hN
  have hG : 1 ≤ G := Real.one_le_rpow hN hη.le
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogPoint : 0 ≤ Real.logb 2 (n:ℝ) := Real.logb_nonneg (by norm_num) hN
  have hLogNat : ((Nat.clog 2 (radius+1):ℕ):ℝ) ≤ Real.log N/Real.log 2+1 := by
    have hMon := Nat.clog_mono_right 2 hRadius
    have hMon' : ((Nat.clog 2 (radius+1):ℕ):ℝ) ≤ (Nat.clog 2 n:ℝ) := by exact_mod_cast hMon
    refine hMon'.trans ?_
    rw [← Real.natCeil_logb_natCast 2 n]
    exact (Nat.ceil_lt_add_one hLogPoint).le
  have hGrowthLog := two_add_log_ratio_le_rpow (N := N) (s := 1) (t := N) (D := 1) hN one_pos hN
    (by norm_num) hη (by simp only [div_one,Real.rpow_one,le_rfl])
  change 2+Real.log (N/1) ≤ (2+1/η)*G at hGrowthLog
  rw [div_one] at hGrowthLog
  have hLog : ((Nat.clog 2 (radius+1):ℕ):ℝ) ≤ Klog*G := by
    have h := div_le_div_of_nonneg_right (show Real.log N ≤ (2+1/η)*G by linarith only [hGrowthLog])
      hLog₂.le
    calc
      _ ≤ Real.log N/Real.log 2+1 := hLogNat
      _ ≤ ((2+1/η)*G)/Real.log 2+G := add_le_add h hG
      _ = _ := by unfold Klog; ring
  have hWidth : mesh+2*rigidity ≤ (meshConstant+2*rigidConstant)*G/N := by
    have h := div_le_div_of_nonneg_right (le_mul_of_one_le_right hMeshC hG) hN₀.le
    calc
      _ ≤ (meshConstant*G/N)+2*(rigidConstant*G/N) :=
        add_le_add (hMeshN.trans h) (mul_le_mul_of_nonneg_left hRigidN (by norm_num))
      _ = _ := by ring
  have hLogSq := pow_le_pow_left₀ (show 0 ≤ ((Nat.clog 2 (radius+1):ℕ):ℝ) by positivity) hLog 2
  have hWidthSq := pow_le_pow_left₀ (show 0 ≤ mesh+2*rigidity by positivity) hWidth 2
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hLogSq (by norm_num : (0:ℝ) ≤ 16)) hWidthSq
    (sq_nonneg _) (by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

end LevyProbe
