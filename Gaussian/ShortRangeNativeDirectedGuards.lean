module

public import Gaussian.ShortRangeNativeCoreGeometry

/-! The original central radius supports all three directed tail alternatives. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set

namespace LevyProbe

/-- The source cut is large enough for all three auxiliary ranks around the
same exact central radius. The guards fit the broader measured interval. -/
theorem eventually_shortRange_native_directedGuards
    {ωA ωW q : ℝ} (hAW : ωA < ωW) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ k₀ K drift speed distance guard : ℕ, ∀ origin : Fin n,
      let N := (n:ℝ)
      let core := ⌊N^ωA⌋₊
      let cut := ⌊q*(k₀:ℝ)⌋₊
      let bridge := core+speed
      let middle := bridge+speed
      let outer := middle+2*speed
      let left := origin.val-cut
      let right := origin.val+cut
      let outerLeft := origin.val-K
      let outerRight := origin.val+K
      N^ωW ≤ (k₀:ℝ) → K ≤ origin.val → origin.val+K < n → cut+drift ≤ K →
      speed ≤ core → distance ≤ speed → guard ≤ core →
      core+speed ≤ bridge ∧ bridge+speed ≤ middle ∧ middle+speed ≤ outer ∧
      max left (outerLeft+drift)+guard+outer ≤ origin.val ∧
      origin.val+outer+guard ≤ min right (outerRight-drift) ∧
      min right (outerRight-drift) < n ∧ middle+2*distance ≤ outer := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (6/q) (sub_pos.mpr hAW)] with n hn h
    k₀ K drift speed distance guard origin N core cut bridge middle outer left right outerLeft outerRight
      hWidth hK hSize hCut hSpeed hDist hGuard
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast (zero_lt_one.trans_le hn)
  have hCore : (core:ℝ) ≤ N^ωA := Nat.floor_le (Real.rpow_nonneg hN.le _)
  have hPow : (6/q)*N^ωA ≤ (k₀:ℝ) := by
    have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN.le ωA)
    rw [← Real.rpow_add hN,sub_add_cancel] at h'
    exact h'.trans hWidth
  have hBase : 6*N^ωA ≤ q*(k₀:ℝ) := by
    rw [div_mul_eq_mul_div] at hPow
    simpa only [mul_comm (k₀:ℝ) q] using (div_le_iff₀ hq).mp hPow
  have hOuter : outer+guard ≤ cut := Nat.le_floor (by
    have hReal : ((outer+guard:ℕ):ℝ) ≤ 6*(core:ℝ) := by
      exact_mod_cast (show outer+guard ≤ 6*core by dsimp only [outer,middle,bridge]; omega)
    exact hReal.trans ((mul_le_mul_of_nonneg_left hCore (by norm_num)).trans hBase))
  have hLeft : outerLeft+drift ≤ left := by dsimp only [outerLeft,left]; omega
  have hRight : right ≤ outerRight-drift := by dsimp only [outerRight,right]; omega
  rw [max_eq_left hLeft,min_eq_left hRight]
  dsimp only [bridge,middle,outer,left,right] at hOuter ⊢
  exact ⟨le_rfl,le_rfl,by omega,by omega,by omega,by omega,by omega⟩

end LevyProbe
