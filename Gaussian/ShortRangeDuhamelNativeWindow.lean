module

public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Original floor masks on the three parabolic clocks. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- The shorter rate mask is exactly the floor mask used by the
physical finite-speed budgets. Its two-time speed is contained in the
Duhamel corridor, and the near/far boundary fits into the energy
block's discarded-tail margin. -/
theorem eventually_shortRangeDuhamel_native_window
    {v η ωLarge δ timeLo timeHi meshLo rigidC rateC : ℝ}
    (hv : 0 < v) (hη : 0 < η) (hLarge : v+3*η < ωLarge) (hLarge₁ : ωLarge ≤ 1)
    (hδ : δ ≤ v) (hTimeLo : 0 < timeLo) (_hTimeHi : 0 ≤ timeHi)
    (hMeshLo : 0 < meshLo) (hRigid : 0 ≤ rigidC) (hRate : 0 ≤ rateC) (steps : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let shortMask := ⌊N^(v+η)⌋₊
      let shortSpeed := ⌊N^(v+2*η)⌋₊
      let corridor := ⌈4*N^(v+2*η)⌉₊
      let large := ⌊N^ωLarge⌋₊
      0 < shortMask ∧ shortMask ≤ large ∧ shortMask ≤ corridor ∧ 2*shortSpeed ≤ corridor ∧
      ∀ elapsed mesh rigidity : ℝ,
        timeLo*N^(v-1) ≤ elapsed → elapsed ≤ timeHi*N^(v-1) →
        meshLo/N ≤ mesh → rigidity ≤ rigidC*N^(δ-1) → N⁻¹/mesh^2 ≤ rateC*N →
        0 < elapsed ∧ elapsed ≤ 1 ∧ 1 ≤ N*elapsed ∧ 0 < mesh ∧
        N*elapsed ≤ (shortMask:ℝ) ∧ N*elapsed ≤ (large:ℝ) ∧
        4*rigidity ≤ mesh*(shortMask:ℝ) ∧
        (16*N⁻¹/(mesh^2*(shortMask:ℝ)))*elapsed ≤ N^(-(η/2)) ∧
        (4*((steps+1:ℕ):ℝ)*((corridor+1:ℕ):ℝ)) ≤ N^(3*η)*(N*elapsed) ∧
        N^(3*η)*(N*elapsed) ≤ ((large/8:ℕ):ℝ) := by
  have hVη : 0 < v+η := by positivity
  have hLV : 0 < ωLarge := by linarith only [hLarge,hv,hη]
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow 2 hVη,
    eventually_shortRangeConstant_le_nat_rpow 32 hLV,
    eventually_shortRangeConstant_le_nat_rpow (2*timeHi) hη,
    eventually_shortRangeConstant_le_nat_rpow (8*rigidC/meshLo) hη,
    eventually_shortRangeConstant_le_nat_rpow (32*rateC*timeHi) (half_pos hη),
    eventually_shortRangeConstant_le_nat_rpow (24*((steps+1:ℕ):ℝ)/timeLo) hη,
    eventually_shortRangeConstant_le_nat_rpow (32*timeHi)
      (show 0 < ωLarge-(v+3*η) by linarith only [hLarge]),
    eventually_shortRangeConstant_le_nat_rpow timeLo⁻¹ hv]
    with n hn hFloor hLargeFloor hWidth hRig hMass hDist hTail hLower
  intro N shortMask shortSpeed corridor large
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hN := zero_lt_one.trans_le hN₁
  let V := N^v
  let A := N^(v+η)
  let S := N^(v+2*η)
  let L := N^ωLarge
  have hV : 0 < V := Real.rpow_pos_of_pos hN _
  have hA : 1 ≤ A := Real.one_le_rpow hN₁ hVη.le
  have hS : 1 ≤ S := Real.one_le_rpow hN₁ (by positivity)
  have hA₂ : 2 ≤ A := hFloor
  have hL : 32 ≤ L := hLargeFloor
  have hAS : A ≤ S := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hη])
  have hSmallLo : A/2 ≤ (shortMask:ℝ) := by
    have h := Nat.lt_floor_add_one A
    linarith only [h,hA₂]
  have hSmallHi : (shortMask:ℝ) ≤ A := Nat.floor_le (by positivity)
  have hSmall : 0 < shortMask := Nat.cast_pos.mp ((half_pos (zero_lt_one.trans_le hA)).trans_le hSmallLo)
  have hBoth : shortMask ≤ large := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hLarge,hη]))
  have hCorrLo : 4*S ≤ (corridor:ℝ) := Nat.le_ceil _
  have hCorrHi : ((corridor+1:ℕ):ℝ) ≤ 6*S := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4*S by positivity)
    change (corridor:ℝ) < 4*S+1 at h
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [h,hS]
  have hShortSpeed : (shortSpeed:ℝ) ≤ S := Nat.floor_le (by positivity)
  have hSS : shortMask ≤ corridor := by
    have h := hSmallHi.trans (hAS.trans (show S ≤ (corridor:ℝ) by linarith only [hCorrLo,hS]))
    exact_mod_cast h
  have hDouble : 2*shortSpeed ≤ corridor := by
    have h : 2*(shortSpeed:ℝ) ≤ (corridor:ℝ) := by linarith only [hShortSpeed,hCorrLo,hS]
    exact_mod_cast h
  refine ⟨hSmall,hBoth,hSS,hDouble,?_⟩
  intro elapsed mesh rigidity hs ht hm hr hRateMesh
  have hScale (w : ℝ) : N*N^(w-1)=N^w := by
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN,show (1:ℝ)+(w-1)=w by ring]
  have hLo : timeLo*V ≤ N*elapsed := by
    have q := mul_le_mul_of_nonneg_left hs hN.le
    change N*(timeLo*N^(v-1)) ≤ N*elapsed at q
    rwa [mul_left_comm,hScale] at q
  have hHi : N*elapsed ≤ timeHi*V := by
    have q := mul_le_mul_of_nonneg_left ht hN.le
    change N*elapsed ≤ N*(timeHi*N^(v-1)) at q
    rwa [mul_left_comm N timeHi,hScale] at q
  have hElapsed := (mul_pos hTimeLo (Real.rpow_pos_of_pos hN _)).trans_le hs
  have hMesh := (div_pos hMeshLo hN).trans_le hm
  have hCount₁ : 1 ≤ N*elapsed := by
    have q := mul_le_mul_of_nonneg_right hLower hTimeLo.le
    rw [inv_mul_cancel₀ hTimeLo.ne',mul_comm (N^v)] at q
    exact q.trans hLo
  have hTimeSmall : N*elapsed ≤ (shortMask:ℝ) := by
    have q := mul_le_mul_of_nonneg_right hWidth hV.le
    change 2*timeHi*V ≤ N^η*V at q
    dsimp only [A,V] at q ⊢
    rw [← Real.rpow_add hN,add_comm η v] at q
    exact hHi.trans ((show timeHi*V ≤ A/2 by linarith only [q]).trans hSmallLo)
  have hTimeLarge := hTimeSmall.trans (show (shortMask:ℝ) ≤ large by exact_mod_cast hBoth)
  have hOne : elapsed ≤ 1 := by
    have hLargeN : (large:ℝ) ≤ N := (Nat.floor_le (Real.rpow_nonneg hN.le ωLarge)).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN₁ hLarge₁)
    apply le_of_mul_le_mul_left _ hN
    rw [mul_one]
    exact hTimeLarge.trans hLargeN
  refine ⟨hElapsed,hOne,hCount₁,hMesh,hTimeSmall,hTimeLarge,?_,?_,?_,?_⟩
  · have hR : 8*rigidC*N^δ ≤ meshLo*A := by
      have q := (div_le_iff₀ hMeshLo).mp hRig
      change 8*rigidC ≤ N^η*meshLo at q
      calc
        _ ≤ (8*rigidC)*V := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ hδ) (by positivity)
        _ ≤ (N^η*meshLo)*V := mul_le_mul_of_nonneg_right q hV.le
        _ = _ := by
          unfold V A
          rw [Real.rpow_add hN]
          ring
    apply le_of_mul_le_mul_right _ hN
    calc
      _ = (4*N)*rigidity := by ring
      _ ≤ (4*N)*(rigidC*N^(δ-1)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 4*rigidC*N^δ := by rw [← hScale δ]; ring
      _ ≤ meshLo*(A/2) := by linarith only [hR]
      _ ≤ meshLo*(shortMask:ℝ) := mul_le_mul_of_nonneg_left hSmallLo hMeshLo.le
      _ ≤ (mesh*(shortMask:ℝ))*N := by
        have q := mul_le_mul_of_nonneg_right ((div_le_iff₀ hN).mp hm) (show 0 ≤ (shortMask:ℝ) by positivity)
        exact q.trans_eq (by ring)
  · have hSmall₀ : 0 < (shortMask:ℝ) := Nat.cast_pos.mpr hSmall
    rw [show (16*N⁻¹/(mesh^2*(shortMask:ℝ)))*elapsed =
      ((16*(N⁻¹/mesh^2))*elapsed)/(shortMask:ℝ) by simp only [div_eq_mul_inv,mul_inv]; ring]
    apply (div_le_iff₀ hSmall₀).mpr
    calc
      _ = (16*(N⁻¹/mesh^2))*elapsed := by ring
      _ ≤ (16*(rateC*N))*elapsed :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRateMesh (by norm_num)) hElapsed.le
      _ = (16*rateC)*(N*elapsed) := by ring
      _ ≤ (16*rateC)*(timeHi*V) := mul_le_mul_of_nonneg_left hHi (by positivity)
      _ = 16*rateC*timeHi*V := by ring
      _ ≤ N^(-(η/2))*(A/2) := by
        have q := mul_le_mul_of_nonneg_right hMass hV.le
        have hEq : N^(-(η/2))*(A/2) = N^(η/2)*V/2 := by
          unfold A V
          simp only [← mul_div_assoc,← Real.rpow_add hN]
          rw [show -(η/2)+(v+η)=η/2+v by ring]
        rw [hEq]
        linarith only [q]
      _ ≤ N^(-(η/2))*(shortMask:ℝ) := mul_le_mul_of_nonneg_left hSmallLo (Real.rpow_nonneg hN.le _)
  · have q := (div_le_iff₀ hTimeLo).mp hDist
    calc
      _ ≤ 4*((steps+1:ℕ):ℝ)*(6*S) := mul_le_mul_of_nonneg_left hCorrHi (by positivity)
      _ = (24*((steps+1:ℕ):ℝ))*S := by ring
      _ ≤ (N^η*timeLo)*S := mul_le_mul_of_nonneg_right q (by positivity)
      _ = N^(3*η)*(timeLo*V) := by
        unfold S V
        calc
          _ = timeLo*(N^η*N^(v+2*η)) := by ring
          _ = timeLo*(N^(3*η)*N^v) := by
            rw [← Real.rpow_add hN,← Real.rpow_add hN]
            congr 1
            ring
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLo (Real.rpow_nonneg hN.le _)
  · have hTailLo : L/32 ≤ ((large/8:ℕ):ℝ) := by
      have hFloorL := Nat.lt_floor_add_one L
      have hDiv : (large:ℝ) ≤ 8*((large/8:ℕ):ℝ)+7 := by
        have h : large ≤ 8*(large/8)+7 := by omega
        exact_mod_cast h
      linarith only [hFloorL,hDiv,hL]
    calc
      _ ≤ N^(3*η)*(timeHi*V) := mul_le_mul_of_nonneg_left hHi (Real.rpow_nonneg hN.le _)
      _ = timeHi*N^(v+3*η) := by unfold V; rw [mul_left_comm,← Real.rpow_add hN,add_comm (3*η)]
      _ ≤ L/32 := by
        have q := mul_le_mul_of_nonneg_right hTail (Real.rpow_nonneg hN.le (v+3*η))
        rw [← Real.rpow_add hN,sub_add_cancel] at q
        linarith only [q]
      _ ≤ _ := hTailLo

end LevyProbe
