module

public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original physical cutoff, mesh and microscopic comparison width. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter
open scoped NNReal

namespace LevyProbe

/-- The original physical mesh and cutoff have the exact integer
rounding required by the generator comparison. The microscopic
rigidity and mesh both fit strictly inside the first smoothing clock. -/
theorem eventually_shortRangeComparison_native_mesh
    {ω₁ ωLarge η ρlo ρhi rigidConstant : ℝ} (hω₁ : 0 < ω₁) (hω : ω₁ < ωLarge)
    (hLarge : ωLarge < 1) (hη : 0 < η) (hη₀ : η < 3*ω₁/5)
    (hρlo : 0 < ρlo) (hρhi : 0 < ρhi) (hRigid : 0 ≤ rigidConstant) :
    ∀ᶠ n : ℕ in atTop, ∀ {ρ : ℝ}, ρlo ≤ ρ → ρ ≤ ρhi →
      let N := (n:ℝ)
      let G := N^η
      let large := ⌊N^ωLarge⌋₊
      let mesh := (N*ρ)⁻¹
      let cutoff := Real.toNNReal (N^ωLarge*mesh)
      let rigidity := rigidConstant*G/N
      let s₀ := N^(3*ω₁/5-1)
      let t₁ := N^(ω₁-1)
      1 < N ∧ 1 ≤ G ∧ 0 < mesh ∧ 0 < cutoff ∧ cutoff ≤ 1 ∧
      N⁻¹ = ρ*mesh ∧ N⁻¹ ≤ ρ ∧ ρhi⁻¹/N ≤ mesh ∧ mesh ≤ ρlo⁻¹/N ∧
      (large:ℝ)*mesh ≤ (cutoff:ℝ) ∧ (cutoff:ℝ) ≤ (large:ℝ)*mesh+mesh ∧
      ρhi⁻¹*N^(ωLarge-1) ≤ (cutoff:ℝ) ∧ (cutoff:ℝ) ≤ ρlo⁻¹*N^(ωLarge-1) ∧
      N^ωLarge/2 ≤ (large:ℝ) ∧ 2*N*t₁ ≤ (large:ℝ) ∧
      0 ≤ rigidity ∧ rigidity ≤ 1/(64*ρhi) ∧
      16*(rigidity+mesh) ≤ min 1 ρlo*s₀ := by
  have hω₀ : 0 < ωLarge := hω₁.trans hω
  have hη₁ : η < 1 := by linarith only [hη₀,hω,hLarge,hω₁]
  have hClock : 0 < min 1 ρlo := lt_min zero_lt_one hρlo
  filter_upwards [eventually_ge_atTop (2:ℕ),
    eventually_shortRangeConstant_le_nat_rpow 2 hω₀,
    eventually_shortRangeConstant_le_nat_rpow 4 (sub_pos.mpr hω),
    eventually_shortRangeConstant_le_nat_rpow ρlo⁻¹ (sub_pos.mpr hLarge),
    eventually_shortRangeConstant_le_nat_rpow ρlo⁻¹ (by norm_num : (0:ℝ) < 1),
    eventually_shortRangeConstant_le_nat_rpow (64*ρhi*rigidConstant) (sub_pos.mpr hη₁),
    eventually_shortRangeConstant_le_nat_rpow (16*(rigidConstant+ρlo⁻¹)/min 1 ρlo) (sub_pos.mpr hη₀)]
    with n hn hLargePower hRange hCut hDensity hRbound hSmooth
  intro ρ hLo hHi N G large mesh cutoff rigidity s₀ t₁
  have hN : 1 < N := by unfold N; exact_mod_cast (show 1<n from hn)
  have hN₀ := zero_lt_one.trans hN
  have hG : 1 ≤ G := Real.one_le_rpow hN.le hη.le
  have hρ := hρlo.trans_le hLo
  have hMesh₀ : 0 < mesh := inv_pos.mpr (mul_pos hN₀ hρ)
  have hMeshLo : ρhi⁻¹/N ≤ mesh := by
    have h := (inv_le_inv₀ hρhi hρ).mpr hHi
    unfold mesh
    rw [mul_inv,mul_comm N⁻¹,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h hN₀.le
  have hMeshHi : mesh ≤ ρlo⁻¹/N := by
    have h := (inv_le_inv₀ hρ hρlo).mpr hLo
    unfold mesh
    rw [mul_inv,mul_comm N⁻¹,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h hN₀.le
  have hNormalize : N⁻¹ = ρ*mesh := by unfold mesh; field_simp [hN₀.ne',hρ.ne']
  have hρN : N⁻¹ ≤ ρ := by
    have hh : ρlo⁻¹ ≤ N := by simpa only [Real.rpow_one] using hDensity
    have q := (inv_le_inv₀ hN₀ (inv_pos.mpr hρlo)).mpr hh
    rw [inv_inv] at q
    exact q.trans hLo
  have hC₀ : 0 < cutoff := Real.toNNReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hN₀ _) hMesh₀)
  have hCutEq : (cutoff:ℝ) = N^ωLarge*mesh := Real.coe_toNNReal _ (by positivity)
  have hPhysics : N^ωLarge/N = N^(ωLarge-1) := by rw [Real.rpow_sub hN₀,Real.rpow_one]
  have hCutLo : ρhi⁻¹*N^(ωLarge-1) ≤ (cutoff:ℝ) := by
    rw [hCutEq,← hPhysics]
    calc
      _ = N^ωLarge*(ρhi⁻¹/N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMeshLo (Real.rpow_nonneg hN₀.le _)
  have hCutHi : (cutoff:ℝ) ≤ ρlo⁻¹*N^(ωLarge-1) := by
    rw [hCutEq,← hPhysics]
    calc
      _ ≤ N^ωLarge*(ρlo⁻¹/N) := mul_le_mul_of_nonneg_left hMeshHi (Real.rpow_nonneg hN₀.le _)
      _ = _ := by ring
  have hCut₁ : cutoff ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    refine hCutHi.trans ?_
    have q := mul_le_mul_of_nonneg_right hCut (Real.rpow_nonneg hN₀.le (ωLarge-1))
    change ρlo⁻¹*N^(ωLarge-1) ≤ N^(1-ωLarge)*N^(ωLarge-1) at q
    rwa [← Real.rpow_add hN₀,show 1-ωLarge+(ωLarge-1)=0 by ring,Real.rpow_zero] at q
  have hBigLo : N^ωLarge/2 ≤ (large:ℝ) := by
    have h := Nat.lt_floor_add_one (N^ωLarge)
    change 2 ≤ N^ωLarge at hLargePower
    linarith only [h,hLargePower]
  have hTimeRoom : 2*N*t₁ ≤ (large:ℝ) := by
    have q := mul_le_mul_of_nonneg_right hRange (Real.rpow_nonneg hN₀.le ω₁)
    change 4*N^ω₁ ≤ N^(ωLarge-ω₁)*N^ω₁ at q
    rw [← Real.rpow_add hN₀,sub_add_cancel] at q
    refine (show 2*N*t₁ = 2*N^ω₁ by
      unfold t₁
      rw [mul_assoc]
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN₀,show (1:ℝ)+(ω₁-1)=ω₁ by ring]).le.trans ?_
    exact (show 2*N^ω₁ ≤ N^ωLarge/2 by linarith only [q]).trans hBigLo
  have hRbound' : rigidity ≤ 1/(64*ρhi) := by
    have q := mul_le_mul_of_nonneg_right hRbound (show 0 ≤ G by positivity)
    change (64*ρhi*rigidConstant)*G ≤ N^(1-η)*N^η at q
    rw [← Real.rpow_add hN₀,sub_add_cancel,Real.rpow_one] at q
    unfold rigidity
    rw [div_le_div_iff₀ hN₀ (by positivity : 0 < 64*ρhi),one_mul]
    nlinarith only [q]
  have hWidth : 16*(rigidity+mesh) ≤ min 1 ρlo*s₀ := by
    have hMeshG : mesh ≤ ρlo⁻¹*G/N :=
      hMeshHi.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right (inv_nonneg.mpr hρlo.le) hG) hN₀.le)
    have q := (div_le_iff₀ hClock).mp hSmooth
    have hP := mul_le_mul_of_nonneg_right q (show 0 ≤ G by positivity)
    change (16*(rigidConstant+ρlo⁻¹))*N^η ≤
      (N^(3*ω₁/5-η)*min 1 ρlo)*N^η at hP
    rw [show (N^(3*ω₁/5-η)*min 1 ρlo)*N^η = N^(3*ω₁/5)*min 1 ρlo by
      rw [mul_right_comm,← Real.rpow_add hN₀,sub_add_cancel]] at hP
    calc
      _ ≤ 16*((rigidConstant*G/N)+(ρlo⁻¹*G/N)) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hMeshG) (by norm_num)
      _ = ((16*(rigidConstant+ρlo⁻¹))*G)/N := by ring
      _ ≤ N^(3*ω₁/5)*min 1 ρlo/N := div_le_div_of_nonneg_right hP hN₀.le
      _ = _ := by unfold s₀; rw [Real.rpow_sub hN₀,Real.rpow_one]; ring
  refine ⟨hN,hG,hMesh₀,hC₀,hCut₁,hNormalize,hρN,hMeshLo,hMeshHi,?_,?_,hCutLo,hCutHi,hBigLo,hTimeRoom,
    by positivity,hRbound',hWidth⟩
  · rw [hCutEq]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hN₀.le _)) hMesh₀.le
  · rw [hCutEq]
    have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (N^ωLarge)).le hMesh₀.le
    simpa only [add_mul,one_mul] using h

end LevyProbe
