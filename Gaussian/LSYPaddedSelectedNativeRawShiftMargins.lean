module

public import Gaussian.LSYPaddedShiftSampling
public import Gaussian.LSYClassicalGridPowers
public import Gaussian.TruncatedCauchyGridProfile
public import Gaussian.ShortRangeIndexSobolev
public import Gaussian.DysonPaddedBroadLower

/-! The full original chart contains the support of the selected label phase. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The endpoint anchors of the original smooth chart lie past the
inverse density conversion of the selected cutoff and its rigidity
allowance. The row window also stays inside the finite padded labels. -/
theorem eventually_lsy_padded_selected_native_shift_margins
    {ρ ω₀ wCut wNear β margin : ℝ} (hρ : 0 < ρ) (hMargin : 0 < margin)
    (hCut : wCut ≤ ω₀/2) (hβ : β ≤ ω₀/2) (hNear : wNear < 1) :
    ∀ᶠ n : ℕ in atTop,
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let origin := dysonPaddedMiddle n
      let outer := ⌊M^wNear⌋₊
      (outer ≤ origin.val ∧ origin.val+outer < 2*n+1) ∧
      ∀ G s : ℝ, 0 < G → s ≤ G^2 → (1/2)*M^(ω₀-1) ≤ κ*s →
        2*(M^(wCut-1)/ρ)+M^(β-1) ≤ margin*(κ*G) := by
  let A := 2/ρ+1
  have hA : 0 < A := by unfold A; positivity
  have hMTop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop d] with n hn
    omega
  have hMcast : Tendsto (fun n : ℕ => ((2*n+1:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hMTop
  have hSmall := ((tendsto_rpow_neg_atTop (sub_pos.mpr hNear)).comp hMcast).eventually_le_const
    (show (0:ℝ) < 1/4 by norm_num)
  have hBulk := hMTop.eventually (eventually_lsy_classical_grid_lt_bulk_mass (ω₀:=ω₀)
    (τ:=1/4) (c:=margin/A) (α:=1) (by norm_num) (div_pos hMargin hA) zero_lt_one)
  filter_upwards [eventually_ge_atTop (1:ℕ),hSmall,hBulk] with n hn hSmall hBulk
  intro M κ origin outer
  have hM : 0 < M := by unfold M; positivity
  have hM₁ : 1 ≤ M := by unfold M; exact_mod_cast Nat.succ_pos (2*n)
  have hκ : 0 < κ := dysonPaddedEnergyScale_pos n
  have hκhalf : 1/2 ≤ κ := (dysonPaddedEnergyScale_bounds n).1
  constructor
  · have hPow : M^wNear ≤ M/4 := by
      change M^(-(1-wNear)) ≤ 1/4 at hSmall
      have h := mul_le_mul_of_nonneg_right hSmall hM.le
      calc
        _ = M^(-(1-wNear))*M := by
          calc
            _ = M^(-(1-wNear))*M^(1:ℝ) := by rw [← Real.rpow_add hM]; congr 1; ring
            _ = _ := by rw [Real.rpow_one]
        _ ≤ (1/4)*M := h
        _ = _ := by ring
    have hFloor : (outer:ℝ) ≤ M^wNear := Nat.floor_le (Real.rpow_nonneg hM.le _)
    have hFour : 4*outer ≤ 2*n+1 := by
      have h : (4:ℝ)*(outer:ℝ) ≤ M := by linarith only [hFloor,hPow]
      unfold M at h
      exact_mod_cast h
    change outer ≤ n ∧ n+outer < 2*n+1
    omega
  · intro G s hG hS hSource
    have hLo : (1/4)*M^(ω₀-1) ≤ κ*s/2 := by linarith only [hSource]
    have hHi : κ*s/2 ≤ (κ*G)^2 := by
      have hκ' : κ/2 ≤ κ^2 := by nlinarith only [mul_le_mul_of_nonneg_left hκhalf hκ.le]
      calc
        _ = (κ/2)*s := by ring
        _ ≤ (κ/2)*G^2 := mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ κ^2*G^2 := mul_le_mul_of_nonneg_right hκ' (sq_nonneg _)
        _ = _ := by rw [mul_pow]
    have hBulk' : M^(ω₀/2-1) < (margin/A)*(κ*G) := by
      simpa only [one_mul] using hBulk (κ*G) (κ*s/2) (mul_pos hκ hG) hLo hHi
    have hCut' := Real.rpow_le_rpow_of_exponent_le hM₁ (sub_le_sub_right hCut 1)
    have hβ' := Real.rpow_le_rpow_of_exponent_le hM₁ (sub_le_sub_right hβ 1)
    calc
      _ ≤ 2*(M^(ω₀/2-1)/ρ)+M^(ω₀/2-1) :=
        add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCut' hρ.le) (by norm_num)) hβ'
      _ = A*M^(ω₀/2-1) := by unfold A; ring
      _ ≤ A*((margin/A)*(κ*G)) := mul_le_mul_of_nonneg_left hBulk'.le hA.le
      _ = _ := by rw [← mul_assoc,mul_div_cancel₀ _ hA.ne']

/-- A native observed rank band embeds in every strictly larger padded
comparison width. This is independent of the random sample and of the charts. -/
theorem shortRange_lsy_native_observed_rank_le_padded_power {n : ℕ} {q w : ℝ}
    (hq : 0 ≤ q) (hqw : q ≤ w) {i : Fin (2*n+1)}
    (hi : i ∈ shortRangeIndexBlock (dysonPaddedMiddle n) ⌊((n+1:ℕ):ℝ)^q⌋₊) :
    |(i:ℝ)-(dysonPaddedMiddle n:ℝ)| ≤ ((2*n+1:ℕ):ℝ)^w := by
  let N := ((n+1:ℕ):ℝ)
  let M := ((2*n+1:ℕ):ℝ)
  let origin := dysonPaddedMiddle n
  have hN : 0 < N := by unfold N; positivity
  have hNM : N ≤ M := by unfold N M; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hM₁ : 1 ≤ M := by unfold M; exact_mod_cast Nat.succ_pos (2*n)
  have hDist : Nat.dist origin.val i.val ≤ ⌊N^q⌋₊ := (Finset.mem_filter.mp hi).2
  have hAbs := abs_flatParticleGrid_sub 0 1 (by norm_num) i origin
  simp only [flatParticleGrid,mul_one,zero_add,one_mul,Nat.dist_comm i.val origin.val] at hAbs
  change |(i:ℝ)-(origin:ℝ)| ≤ M^w
  rw [hAbs]
  calc
    _ ≤ (⌊N^q⌋₊:ℝ) := by exact_mod_cast hDist
    _ ≤ N^q := Nat.floor_le (Real.rpow_nonneg hN.le _)
    _ ≤ M^q := Real.rpow_le_rpow hN.le hNM hq
    _ ≤ M^w := Real.rpow_le_rpow_of_exponent_le hM₁ hqw

end LevyProbe
