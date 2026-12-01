module

public import Gaussian.ShortRangeDuhamelPowerScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Original rank and physical scales for the cutoff profile exterior. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- The actual exterior witnesses, nearby initial source sites, and
large-mask finite-speed radius fit within the original central force
core. The physical gap is the same cutoff length used by the
continuum derivative tails. -/
theorem eventually_shortRangeComparison_exterior_scale_geometry
    {ωℓ ωA η εB rigidMeshConstant : ℝ} (hℓ : 0 ≤ ωℓ) (hη : 0 < η)
    (hB : 0 < εB) (hA : ωℓ+2*η < ωA) (hRigid : 0 ≤ rigidMeshConstant) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let core := ⌊N^ωA⌋₊
      let half := core/2
      let separation := core/8
      let large := ⌊N^ωℓ⌋₊
      let speed := ⌊N^(ωℓ+η)⌋₊
      let nearby := ⌊N^(ωℓ+2*η)⌋₊
      let sourceWidth := ⌊N^(ωA-εB)⌋₊
      16 ≤ core ∧ half+large ≤ core ∧ 2*speed ≤ nearby ∧
      sourceWidth+nearby+separation ≤ half ∧ sourceWidth+2*speed ≤ core ∧
      ∀ {mesh rigidity : ℝ}, 0 ≤ mesh →
        rigidity ≤ rigidMeshConstant*N^η*mesh →
        rigidity+N^η*(N^ωℓ*mesh) ≤ mesh*(separation:ℝ) := by
  have hA₀ : 0 < ωA := by linarith only [hA,hℓ,hη]
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow 32 hA₀,
    eventually_shortRangeConstant_le_nat_rpow 32 hB,
    eventually_shortRangeConstant_le_nat_rpow 32 (sub_pos.mpr hA),
    eventually_shortRangeConstant_le_nat_rpow 4 hη,
    eventually_shortRangeConstant_le_nat_rpow (32*(rigidMeshConstant+1))
      (show 0 < ωA-(ωℓ+η) by linarith only [hA,hη])]
    with n hn hCorePower hSourcePower hNearPower hSpeedPower hGapPower
  intro N core half separation large speed nearby sourceWidth
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hN := zero_lt_one.trans_le hN₁
  let P := N^ωA
  have hP : 32 ≤ P := hCorePower
  have hCoreLo : P/2 ≤ (core:ℝ) := by
    have q := Nat.lt_floor_add_one P
    linarith only [q,hP]
  have hCore₁ : 16 ≤ core := by
    have h : (16:ℝ) ≤ (core:ℝ) := by linarith only [hCoreLo,hP]
    exact_mod_cast h
  have hCount (exponent : ℝ) (hScale : 32 ≤ N^(ωA-exponent)) :
      16*⌊N^exponent⌋₊ ≤ core := by
    have q := mul_le_mul_of_nonneg_right hScale (Real.rpow_nonneg hN.le exponent)
    rw [← Real.rpow_add hN,sub_add_cancel] at q
    have hC : 16*(⌊N^exponent⌋₊:ℝ) ≤ (core:ℝ) := calc
      _ ≤ 16*N^exponent := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hN.le _)) (by norm_num)
      _ ≤ P/2 := by unfold P; linarith only [q]
      _ ≤ _ := hCoreLo
    exact_mod_cast hC
  have hSource : 16*sourceWidth ≤ core := hCount _
    (by rw [show ωA-(ωA-εB) = εB by ring]; exact hSourcePower)
  have hNear : 16*nearby ≤ core := hCount _ hNearPower
  have hLarge : large ≤ nearby := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hη]))
  have hNearS : 2*speed ≤ nearby := by
    have hSpeedHi : (speed:ℝ) ≤ N^(ωℓ+η) := Nat.floor_le (Real.rpow_nonneg hN.le _)
    have q := mul_le_mul_of_nonneg_right hSpeedPower (Real.rpow_nonneg hN.le (ωℓ+η))
    change 4*N^(ωℓ+η) ≤ N^η*N^(ωℓ+η) at q
    rw [← Real.rpow_add hN,show η+(ωℓ+η)=ωℓ+2*η by ring] at q
    have hSp : 1 ≤ N^(ωℓ+η) := Real.one_le_rpow hN₁ (by linarith only [hℓ,hη])
    have hFloor := Nat.lt_floor_add_one (N^(ωℓ+2*η))
    have hC : 2*(speed:ℝ) ≤ (nearby:ℝ) := by
      have hF : N^(ωℓ+2*η) < (nearby:ℝ)+1 := hFloor
      linarith only [hSpeedHi,q,hF,hSp]
    exact_mod_cast hC
  refine ⟨hCore₁,?_,hNearS,?_,by omega,?_⟩
  · dsimp only [half]
    omega
  · dsimp only [half,separation]
    omega
  · intro mesh rigidity hMesh hRig
    have hSep : P/32 ≤ (separation:ℝ) := by
      have hFloor := Nat.lt_floor_add_one P
      have hCast : (core:ℝ) ≤ 8*(separation:ℝ)+7 := by
        have h : core ≤ 8*separation+7 := by unfold separation; omega
        exact_mod_cast h
      linarith only [hFloor,hCast,hP]
    have q := mul_le_mul_of_nonneg_right hGapPower (Real.rpow_nonneg hN.le (ωℓ+η))
    change (32*(rigidMeshConstant+1))*N^(ωℓ+η) ≤ N^(ωA-(ωℓ+η))*N^(ωℓ+η) at q
    rw [← Real.rpow_add hN,sub_add_cancel] at q
    have hExp : N^η ≤ N^(ωℓ+η) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hℓ])
    calc
      _ ≤ (rigidMeshConstant*N^η)*mesh+N^η*(N^ωℓ*mesh) := add_le_add hRig le_rfl
      _ = (rigidMeshConstant*N^η+N^(ωℓ+η))*mesh := by rw [Real.rpow_add hN]; ring
      _ ≤ ((rigidMeshConstant+1)*N^(ωℓ+η))*mesh := by
        apply mul_le_mul_of_nonneg_right _ hMesh
        have u := mul_le_mul_of_nonneg_left hExp hRigid
        linarith only [u]
      _ ≤ (P/32)*mesh := mul_le_mul_of_nonneg_right (by unfold P; linarith only [q]) hMesh
      _ ≤ _ := (mul_le_mul_of_nonneg_right hSep hMesh).trans_eq (mul_comm _ _)

end LevyProbe
