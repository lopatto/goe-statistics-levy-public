module

public import Gaussian.GOEShiftHeatProfileGaussian
public import Gaussian.ShortRangeDuhamelPowerScales

/-! The exact native preimage of the padded heat profile has bounded clocks.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- The time and cutoff radius both scale by the inverse density-preserving
compression. In native size the resulting power differs by at most a
fixed factor from its nominal value. -/
theorem lsy_native_preimage_padded_power_bounds {N M w : ℝ}
    (hN : 0 < N) (hNM : N ≤ M) (hM₂ : M ≤ 2*N) (hw : 0 ≤ w) :
    N^(w-1) ≤ M^(w-1)/(N/M) ∧ M^(w-1)/(N/M) ≤ (2:ℝ)^w*N^(w-1) := by
  have hM := hN.trans_le hNM
  have hEq : M^(w-1)/(N/M) = M^w/N := by
    rw [Real.rpow_sub hM,Real.rpow_one]
    field_simp
  rw [hEq]
  constructor
  · rw [Real.rpow_sub hN,Real.rpow_one]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hN.le hNM hw) hN.le
  · rw [Real.rpow_sub hN,Real.rpow_one,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Real.rpow_le_rpow hM.le hM₂ hw).trans_eq
      (Real.mul_rpow (by norm_num) hN.le)) hN.le

/-- In size N, Appendix C uses the exact inverse-compressed profile from
size 2N-1. Its characteristic approximation and logarithmic variance
apply with no replacement of the time, jump cutoff, or spatial cutoff. -/
theorem eventually_goe_nativePaddedShift_gaussian_log_bounds
    {q α ωℓ δ : ℝ} (hq : 0 < q) (hq' : q < 1/128) (hα : 0 < α)
    (hSlack : α < 1-64*q) (hJump : 64*q < ωℓ) (hδ : 0 < δ)
    {density : ℝ≥0} (hρ : 0 < density) :
    let M (n : ℕ) := ((2*n-1:ℕ):ℝ)
    let compression (n : ℕ) := (n:ℝ)/(M n)
    let time (n : ℕ) := Real.toNNReal ((M n)^(64*q-1)/(compression n))
    let cutoff (n : ℕ) := Real.toNNReal ((M n)^ωℓ*((M n)*(density:ℝ))⁻¹/(compression n))
    let r (n : ℕ) := (M n)^(64*q+α-1)/(compression n)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
      let g := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      let μ := goe n
      let m := ∫ w, shiftSpectralStatistic f w ∂μ
      let v := goeShiftGaussianVariance f
      c*Real.log (n:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ C*Real.log (n:ℝ) ∧
      |m| ≤ C*(n:ℝ)^δ ∧ ∀ s : ℝ, |s| ≤ (n:ℝ)^q →
        ‖charFun (μ.map (shiftSpectralStatistic g)) s-charFun (gaussianReal m v) s‖ ≤ C*(n:ℝ)^(-3*q) := by
  intro M compression time cutoff r
  apply eventually_goe_rawHeatProfile_gaussian_log_bounds_of_bounded_clock hq hq' hα hSlack
    (a:=1) (b:=(2:ℝ)^(64*q)) (r₀:=1) (r₁:=(2:ℝ)^(64*q+α))
    zero_lt_one zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _) hδ hρ time cutoff r
  filter_upwards [eventually_gt_atTop (0:ℕ),
    eventually_shortRangeConstant_le_nat_rpow (density:ℝ) (sub_pos.mpr hJump)] with n hn hρN
  let N := (n:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hNM : N ≤ M n := by
    change (n:ℝ) ≤ ((2*n-1:ℕ):ℝ)
    exact_mod_cast (show n ≤ 2*n-1 by omega)
  have hM₂ : M n ≤ 2*N := by
    change ((2*n-1:ℕ):ℝ) ≤ 2*(n:ℝ)
    exact_mod_cast (show 2*n-1 ≤ 2*n by omega)
  have hM := hN.trans_le hNM
  have hcompression : 0 < compression n := div_pos hN hM
  have ht : (time n:ℝ) = (M n)^(64*q-1)/(compression n) := Real.coe_toNNReal _ (by positivity)
  obtain ⟨htLo,htHi⟩ := lsy_native_preimage_padded_power_bounds hN hNM hM₂
    (show 0 ≤ 64*q by positivity)
  obtain ⟨hrLo,hrHi⟩ := lsy_native_preimage_padded_power_bounds hN hNM hM₂
    (show 0 ≤ 64*q+α by positivity)
  simp only [one_mul]
  refine ⟨by simpa only [ht] using htLo,by simpa only [ht] using htHi,?_,hrLo,hrHi⟩
  apply Real.toNNReal_mono
  apply div_le_div_of_nonneg_right _ hcompression.le
  have hρ' : 0 < (density:ℝ) := hρ
  have hρM : (density:ℝ) ≤ (M n)^(ωℓ-64*q) := hρN.trans
    (Real.rpow_le_rpow hN.le hNM (sub_nonneg.mpr hJump.le))
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (mul_pos hM hρ')).mpr
  calc
    _ = (density:ℝ)*(M n)^(64*q) := by
      rw [Real.rpow_sub hM,Real.rpow_one]
      field_simp
    _ ≤ (M n)^(ωℓ-64*q)*(M n)^(64*q) :=
      mul_le_mul_of_nonneg_right hρM (Real.rpow_nonneg hM.le _)
    _ = _ := by rw [← Real.rpow_add hM,sub_add_cancel]

end LevyProbe
