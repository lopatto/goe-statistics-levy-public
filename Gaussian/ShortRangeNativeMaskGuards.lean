module

public import Gaussian.ShortRangeWideRankEndpoints
public import Gaussian.ShortRangeNativeVarianceClock

/-! The floor-native source mask has both its retained and its omitted halos. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set

namespace LevyProbe

/-- The symmetric source cutoff contains the entire omitted-force core
and a full drift-range halo. Its own drift-range halo is inside the
wider measured classical interval. -/
theorem eventually_shortRange_native_maskGuards
    {ωℓ ωA ωW q : ℝ} (hℓ : 0 < ωℓ) (hℓA : ωℓ ≤ ωA)
    (hAW : ωA < ωW) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ (k₀ : ℕ) (W : ℝ),
      let N := (n:ℝ)
      let k := ⌊N^ωℓ⌋₊
      let A := ⌊N^ωA⌋₊
      let J := ⌊q*(k₀:ℝ)⌋₊
      let K := ⌊W⌋₊
      N^ωW ≤ W → W ≤ (k₀:ℝ) → q*(k₀:ℝ) ≤ W/2 →
      1 ≤ k ∧ A+k+1 ≤ J ∧ J+k ≤ K := by
  have hℓW : ωℓ < ωW := hℓA.trans_lt hAW
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_shortRangeConstant_le_nat_rpow 2 hℓ,
    eventually_shortRangeConstant_le_nat_rpow 2 (sub_pos.mpr hℓW),
    eventually_shortRangeConstant_le_nat_rpow (3/q) (sub_pos.mpr hAW)] with
    n hn hNell hHalo hCore k₀ W N k A J K hW hWk hFrac
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hk : 1 ≤ k := Nat.le_floor (by
    simpa only [Nat.cast_one] using ((by norm_num : (1:ℝ) ≤ 2).trans hNell))
  have hNellA : N^ωℓ ≤ N^ωA := Real.rpow_le_rpow_of_exponent_le hN₁ hℓA
  have hNell₀ : 0 ≤ N^ωℓ := Real.rpow_nonneg hN.le _
  have hNA₀ : 0 ≤ N^ωA := Real.rpow_nonneg hN.le _
  have hNA₁ : 1 ≤ N^ωA := Real.one_le_rpow hN₁ (hℓ.le.trans hℓA)
  have hkPow : (k:ℝ) ≤ N^ωℓ := Nat.floor_le hNell₀
  have hAPow : (A:ℝ) ≤ N^ωA := Nat.floor_le hNA₀
  have hJcut : (J:ℝ) ≤ q*(k₀:ℝ) := Nat.floor_le (by positivity)
  change 3/q ≤ N^(ωW-ωA) at hCore
  change 2 ≤ N^(ωW-ωℓ) at hHalo
  have hCore' : (3/q)*N^ωA ≤ N^ωW := by
    have h := mul_le_mul_of_nonneg_right hCore hNA₀
    rwa [← Real.rpow_add hN,sub_add_cancel] at h
  have hCore'' : 3*N^ωA ≤ q*(k₀:ℝ) := by
    have h : (3*N^ωA)/q ≤ (k₀:ℝ) :=
      (by rw [← div_mul_eq_mul_div]; exact hCore'.trans (hW.trans hWk))
    simpa only [mul_comm (k₀:ℝ) q] using (div_le_iff₀ hq).mp h
  have hHalo' : 2*N^ωℓ ≤ W := by
    have h := mul_le_mul_of_nonneg_right hHalo hNell₀
    rw [← Real.rpow_add hN,sub_add_cancel] at h
    exact h.trans hW
  refine ⟨hk,Nat.le_floor ?_,Nat.le_floor ?_⟩
  · push_cast
    exact (show (A:ℝ)+(k:ℝ)+1 ≤ 3*N^ωA by linarith only [hAPow,hkPow,hNellA,hNA₁]).trans hCore''
  · push_cast
    linarith only [hJcut,hFrac,hkPow,hHalo']

end LevyProbe
