module

public import Gaussian.GOEShiftHeatProfileVariance
public import Gaussian.ShiftCharacteristicGoodEvent
import Gaussian.GOEOperatorNormTail
import Gaussian.PolynomialSpectrumBound
import Gaussian.ShiftMesoscopicTestBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Removing the distant cutoff from the actual reference GOE statistic. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal Matrix

namespace LevyProbe

/-- The compact and raw heat-profile tests coincide on the GOE spectral
corridor, so their characteristic error is exponentially small at every
frequency. -/
theorem norm_charFun_goe_heatProfile_sub_raw_le
    {n : ℕ} (hn : 0 < n) {time density cutoff : ℝ≥0}
    (ht : 0 < time) (hρ : 0 < density) (hc : 0 < cutoff) (r s : ℝ) :
    let f := goeShiftHeatProfileTest time density cutoff r
    let g := goeShiftRawHeatProfileTest time density cutoff r
    ‖charFun ((goe n).map (shiftSpectralStatistic f)) s -
      charFun ((goe n).map (shiftSpectralStatistic g)) s‖ ≤
      4 * Real.exp (-(7/300:ℝ)*(n : ℝ)) := by
  intro f g
  let S : Set (UpperEntries n) :=
    {w | ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill w)‖ < 3}
  let χ (x : ℝ) := scaledShiftCutoff r ((density : ℝ)*x)
  have hS : MeasurableSet S :=
    measurableSet_lt (continuous_symmetricFill_opNorm n).measurable measurable_const
  have hSc : Sᶜ = {w | 3 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill w)‖} := by
    ext w
    simp only [S, mem_compl_iff, mem_setOf_eq, not_lt]
  have hf : Continuous f := (contDiff_physicalShiftCutoffTest _ (contDiff_scaledShiftCutoff r)
    (contDiff_truncatedCauchyLabelDensity ht hρ hc)).continuous
  have hχ : ContDiff ℝ 1 χ := ((contDiff_scaledShiftCutoff r).comp
    (contDiff_const.mul contDiff_id)).of_le (by simp)
  have hg : Continuous g := (contDiff_two_cutoffShiftPrimitive hχ
    ((contDiff_truncatedCauchyLebesgueDensity ht hρ hc).of_le (by simp))).continuous
  have hEq : EqOn (shiftSpectralStatistic f) (shiftSpectralStatistic g) S := by
    intro w hw
    unfold shiftSpectralStatistic
    apply Finset.sum_congr rfl
    intro i _
    exact goeShiftHeatProfileTest_eq_raw_of_abs_le_three hρ r
      ((abs_eigenvalue_le_symmetricFill_opNorm w i).trans (show ‖_‖ < 3 from hw).le)
  have hBound := norm_charFun_map_sub_le_of_eqOn (μ := goe n) (measurable_shiftSpectralStatistic hf.measurable)
    (measurable_shiftSpectralStatistic hg.measurable) hS hEq s
  refine hBound.trans ?_
  rw [hSc]
  refine (mul_le_mul_of_nonneg_left (measureReal_goe_operatorNorm_ge_le hn (R := 3) le_rfl)
    zero_le_two).trans_eq ?_
  rw [show -(7/2700:ℝ)*3^2=-(7/300:ℝ) by norm_num]
  ring

private theorem eventually_exp_neg_natCast_le_rpow_neg {b : ℝ} (hb : 0 < b) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-b*(n : ℝ)) ≤ (n : ℝ)^(-D) := by
  have hGrow : Tendsto (fun n : ℕ => Real.exp (b*(n : ℝ))/(n : ℝ)^D) atTop atTop :=
    (tendsto_exp_mul_div_rpow_atTop D b hb).comp tendsto_natCast_atTop_atTop
  filter_upwards [hGrow.eventually (eventually_gt_atTop (1:ℝ)), eventually_gt_atTop (0:ℕ)]
    with n hN hn
  have hN₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := (lt_div_iff₀ (Real.rpow_pos_of_pos hN₀ D)).mp hN
  rw [one_mul] at h
  calc
    _ = (Real.exp (b*(n:ℝ)))⁻¹ := by rw [← Real.exp_neg, neg_mul]
    _ ≤ ((n : ℝ)^D)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hN₀ D) h.le
    _ = _ := (Real.rpow_neg hN₀.le _).symm

/-- The raw GOE heat comparison accepts any lower-bounded positive time. -/
theorem eventually_norm_charFun_goe_rawHeatProfile_sub_gaussianReal_le_power_of_time_lower
    {q c : ℝ} (hc₀ : 0 < c) (hq : 0 < q) (hq' : q < 1/128) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^(64*q-1) ≤ (time n : ℝ) ∧ (time n : ℝ) ≤ 1 ∧
      time n ≤ cutoff n ∧ (time n : ℝ) ≤ r n ∧ 2*r n < (density : ℝ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s| ≤ (n : ℝ)^q →
      let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
      let g := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      let μ := goe n
      let m := ∫ w, shiftSpectralStatistic f w ∂μ
      ‖charFun (μ.map (shiftSpectralStatistic g)) s -
        charFun (gaussianReal m (goeShiftGaussianVariance f)) s‖ ≤ C*(n : ℝ)^(-3*q) := by
  obtain ⟨C,hC,hComp⟩ :=
    eventually_norm_charFun_goe_heatProfile_sub_gaussianReal_le_power_of_time_lower hc₀ hq hq' hρ time cutoff r hScale
  refine ⟨C+4, by positivity,?_⟩
  filter_upwards [hComp,hScale,eventually_gt_atTop (0:ℕ),
    eventually_exp_neg_natCast_le_rpow_neg (by norm_num : 0 < (7/300:ℝ)) (3*q)]
    with n hComp hTime hn hExp
  intro s hs f g μ m
  have htR : 0 < (time n : ℝ) :=
    (mul_pos hc₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).trans_le hTime.1
  have ht : 0 < time n := htR
  have hc : 0 < cutoff n := ht.trans_le hTime.2.2.1
  have hN := norm_charFun_goe_heatProfile_sub_raw_le hn ht hρ hc (r n) s
  have hExp' : Real.exp (-(7/300:ℝ)*(n:ℝ)) ≤ (n:ℝ)^(-3*q) := by
    simpa only [neg_mul] using hExp
  let A := charFun (μ.map (shiftSpectralStatistic f)) s
  let B := charFun (μ.map (shiftSpectralStatistic g)) s
  let D := charFun (gaussianReal m (goeShiftGaussianVariance f)) s
  change ‖B-D‖ ≤ _
  have hTriangle : ‖B-D‖ ≤ ‖A-B‖ + ‖A-D‖ := by
    have h := norm_add_le (B-A) (A-D)
    rwa [sub_add_sub_cancel, norm_sub_rev B A] at h
  refine hTriangle.trans ((add_le_add hN (hComp s hs)).trans ?_)
  calc
    _ ≤ 4*(n:ℝ)^(-3*q)+C*(n:ℝ)^(-3*q) :=
      add_le_add (mul_le_mul_of_nonneg_left hExp' (by norm_num)) le_rfl
    _ = _ := by ring

/-- The Gaussian comparison holds for the original physical shift test.
The Gaussian mean and variance are computed from the compactified
test, with the same exact variance on the semicircle interval. -/
theorem eventually_norm_charFun_goe_rawHeatProfile_sub_gaussianReal_le_power
    {q : ℝ} (hq : 0 < q) (hq' : q < 1/128) {density : ℝ≥0} (hρ : 0 < density)
    (time cutoff : ℕ → ℝ≥0) (r : ℕ → ℝ)
    (hScale : ∀ᶠ n : ℕ in atTop, (time n : ℝ) = (n : ℝ)^(64*q-1) ∧
      time n ≤ cutoff n ∧ (time n : ℝ) ≤ r n ∧ 2*r n < (density : ℝ)) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s| ≤ (n : ℝ)^q →
      let f := goeShiftHeatProfileTest (time n) density (cutoff n) (r n)
      let g := goeShiftRawHeatProfileTest (time n) density (cutoff n) (r n)
      let μ := goe n
      let m := ∫ w, shiftSpectralStatistic f w ∂μ
      ‖charFun (μ.map (shiftSpectralStatistic g)) s -
        charFun (gaussianReal m (goeShiftGaussianVariance f)) s‖ ≤ C*(n : ℝ)^(-3*q) := by
  exact eventually_norm_charFun_goe_rawHeatProfile_sub_gaussianReal_le_power_of_time_lower
    (show (0:ℝ)<1 by norm_num) hq hq' hρ time cutoff r
    (eventually_goeShiftHeatProfileScale_of_exact_time hq' time cutoff r hScale)

end LevyProbe
