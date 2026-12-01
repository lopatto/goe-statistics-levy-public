module

public import Gaussian.ShortRangeDuhamelPowerScales

/-! Fractional classical bulk windows leave space for the polynomial guards. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter

namespace LevyProbe

/-- Any fixed separation between two bulk fractions absorbs an integer
guard of strictly smaller order than the common bulk label width. -/
theorem eventually_shortRange_bulk_fraction_guard {p q c A u v : ℝ}
    (hpq : p < q) (hc : 0 < c) (hu : 0 ≤ u) (huv : u < v) :
    ∀ᶠ n : ℕ in atTop, ∀ K guard : ℕ,
      c*(n:ℝ)^q ≤ (K:ℝ) →
      (guard:ℝ) ≤ A*(n:ℝ)^p →
      ⌊u*(K:ℝ)⌋₊+guard ≤ ⌊v*(K:ℝ)⌋₊ := by
  have hGap : 0 < v-u := sub_pos.mpr huv
  have hGain : 0 < (v-u)*c := mul_pos hGap hc
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (A/((v-u)*c)) (sub_pos.mpr hpq)] with
      n hn hScale K guard hK hGuard
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have h1 := (div_le_iff₀ hGain).mp hScale
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn₀.le p)
  have hBudget : A*(n:ℝ)^p ≤ (v-u)*(K:ℝ) := calc
    _ ≤ ((n:ℝ)^(q-p)*((v-u)*c))*(n:ℝ)^p := h2
    _ = (v-u)*(c*(n:ℝ)^q) := by
      rw [show ((n:ℝ)^(q-p)*((v-u)*c))*(n:ℝ)^p =
        (v-u)*(c*((n:ℝ)^(q-p)*(n:ℝ)^p)) by ring]
      rw [← Real.rpow_add hn₀,sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left hK hGap.le
  have hLeft : (⌊u*(K:ℝ)⌋₊:ℝ) ≤ u*(K:ℝ) := Nat.floor_le (by positivity)
  apply Nat.le_floor
  push_cast
  have h := hGuard.trans hBudget
  nlinarith only [hLeft,h]

/-- The deterministic left and right rank inequalities used by the cutoff
and the omitted drift follow from the same centered integer band margins. -/
theorem shortRange_centered_bulk_guard_geometry {n center outerRadius kernelRadius rigidRadius guard range : ℕ}
    (hL : rigidRadius ≤ center) (hR : center+rigidRadius < n)
    (hCut : outerRadius+guard ≤ kernelRadius) (hRigid : kernelRadius+range ≤ rigidRadius) :
    let left := center-kernelRadius
    let right := center+kernelRadius
    let outerLeft := center-rigidRadius
    let outerRight := center+rigidRadius
    left ≤ right ∧ outerLeft+range ≤ left ∧ right+range ≤ outerRight ∧
      max left (outerLeft+range)+guard+outerRadius ≤ center ∧
      center+outerRadius+guard ≤ min right (outerRight-range) ∧ min right (outerRight-range) < n := by
  intro left right outerLeft outerRight
  dsimp only [left,right,outerLeft,outerRight]
  have hMax : max (center-kernelRadius) (center-rigidRadius+range) = center-kernelRadius := by
    apply max_eq_left
    omega
  have hMin : min (center+kernelRadius) (center+rigidRadius-range) = center+kernelRadius := by
    apply min_eq_left
    omega
  rw [hMax,hMin]
  omega

end LevyProbe
