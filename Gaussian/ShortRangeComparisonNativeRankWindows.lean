module

public import Gaussian.ShortRangeComparisonExteriorScaleGeometry
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rank windows for the actual sources, observers, Nash bounds, and flat grid. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set

namespace LevyProbe

/-- The source and final-row focus, two cutoff-speed buffers, and
the half-cutoff comparison blocks fit into the same flat bulk. -/
theorem eventually_shortRangeComparison_native_rank_windows
    {ωℓ ωA η εB : ℝ} (hℓ : 0 < ωℓ) (hη : 0 < η) (hB : 0 < εB)
    (hA : ωℓ+2*η < ωA) (hA₁ : ωA < 1) :
    ∀ᶠ n : ℕ in atTop,
      let N := (n:ℝ)
      let ell := ⌊N^ωℓ⌋₊
      let speed := ⌊N^(ωℓ+η)⌋₊
      let core := ⌊N^ωA⌋₊
      let sourceWidth := ⌊N^(ωA-εB)⌋₊
      let focus := sourceWidth+ell/5
      let inner := focus+2*speed
      let nash := inner+2*speed
      16 ≤ n ∧ 16 ≤ ell ∧ nash ≤ core ∧ focus+ell/2 ≤ core ∧
      sourceWidth+ell/8 ≤ core ∧ core+ell ≤ n/8 ∧
      ∀ center : Fin n, center.val = (n-1)/2 →
        core+ell ≤ center.val ∧ center.val+(core+ell) < n ∧
        (∀ i : Fin n, Nat.dist i.val center.val ≤ focus →
          ell/2 ≤ i.val ∧ i.val+ell/2 < n) := by
  have hA₀ : 0 < ωA := by linarith only [hA,hℓ,hη]
  filter_upwards [eventually_ge_atTop (16:ℕ),
    eventually_shortRangeConstant_le_nat_rpow 17 hℓ,
    eventually_shortRangeConstant_le_nat_rpow 2 hA₀,
    eventually_shortRangeConstant_le_nat_rpow 64 hB,
    eventually_shortRangeConstant_le_nat_rpow 64 (show 0 < ωA-(ωℓ+η) by linarith only [hA,hη]),
    eventually_shortRangeConstant_le_nat_rpow 64 (sub_pos.mpr hA₁)]
    with n hn hE hCorePower hSourcePower hSpeedPower hCount
  intro N ell speed core sourceWidth focus inner nash
  have hN : 0 < N := Nat.cast_pos.mpr (by omega)
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ n by omega)
  have hEll : 16 ≤ ell := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg hN.le _)).mpr
    exact (by norm_num : (16:ℝ) ≤ 17).trans hE
  have hCoreHalf : N^ωA/2 ≤ (core:ℝ) := by
    have hh := Nat.lt_floor_add_one (N^ωA)
    change 2 ≤ N^ωA at hCorePower
    linarith only [hh,hCorePower]
  have hSmall (q : ℝ) (hq : 64 ≤ N^(ωA-q)) : 32*⌊N^q⌋₊ ≤ core := by
    have h := mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hN.le q)
    rw [← Real.rpow_add hN,sub_add_cancel] at h
    have hc : 32*(⌊N^q⌋₊:ℝ) ≤ (core:ℝ) := calc
      _ ≤ 32*N^q := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hN.le _)) (by norm_num)
      _ ≤ N^ωA/2 := by linarith only [h]
      _ ≤ _ := hCoreHalf
    exact_mod_cast hc
  have hSource : 32*sourceWidth ≤ core := hSmall _ (by
    rw [show ωA-(ωA-εB)=εB by ring]; exact hSourcePower)
  have hSpeed : 32*speed ≤ core := hSmall _ hSpeedPower
  have hES : ell ≤ speed := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hη]))
  have hEC : ell ≤ core := by omega
  have hCoreN : 64*core ≤ n := by
    have q := mul_le_mul_of_nonneg_right hCount (Real.rpow_nonneg hN.le ωA)
    rw [← Real.rpow_add hN,sub_add_cancel,Real.rpow_one] at q
    have hh : 64*(core:ℝ) ≤ N :=
      (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hN.le _)) (by norm_num)).trans q
    unfold N at hh
    exact_mod_cast hh
  have hBlock : focus+ell/2 ≤ core := by unfold focus; omega
  have hNash : nash ≤ core := by unfold nash inner focus; omega
  have hCut : core+ell ≤ n/8 := by omega
  refine ⟨hn,hEll,hNash,hBlock,by omega,hCut,?_⟩
  intro center hCenter
  have hLeft : core+ell ≤ center.val := by omega
  have hRight : center.val+(core+ell) < n := by omega
  refine ⟨hLeft,hRight,?_⟩
  intro i hi
  unfold Nat.dist at hi
  exact ⟨by omega,by omega⟩

end LevyProbe
