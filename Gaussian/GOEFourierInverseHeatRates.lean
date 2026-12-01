module

public import Gaussian.GOEFourierInverseHeat
public import Gaussian.ShiftFourierKernelDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial error budgets for the local inverse heat argument on the
logarithmic GOE variance scale. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal Topology

namespace LevyProbe

/-- On a sufficiently narrow fixed band, each fixed absolute moment of the
inverse kernel loses an arbitrarily small power at logarithmic variance. -/
theorem exists_eventually_integral_abs_pow_mul_shiftInverseHeatKernel_le_of_log_variance
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) {S V η : ℝ} (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hBand : tsupport κ ⊆ Icc (-S) S) (hEta : 2 * Real.pi ^ 2 * V * S ^ 2 < η)
    (m : ℕ) : ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ v : ℝ≥0, (v : ℝ) ≤ V * Real.log n →
      (∫ y, |y| ^ m * ‖shiftInverseHeatKernel v κ y‖) ≤ C * (n : ℝ) ^ η := by
  obtain ⟨B, hB, hKernel⟩ := exists_integral_abs_pow_mul_shiftInverseHeatKernel_le hκ hS hBand m
  let c := 2 * Real.pi ^ 2 * V
  let g := c * S ^ 2
  let p := m + 2
  let θ := η - g
  have hc : 0 ≤ c := by unfold c; positivity
  have hθ : 0 < θ := sub_pos.mpr hEta
  refine ⟨B * (1 + c) ^ p, by positivity, ?_⟩
  let hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1
  have hGrowth := ((isLittleO_log_rpow_rpow_atTop (p : ℝ) hθ).comp_tendsto hNat).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hLog, hGrowth] with n hn hLogN hGrowthN
  intro v hv
  let a := 2 * Real.pi ^ 2 * (v : ℝ)
  let l := Real.log n
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl : 1 ≤ l := hLogN
  have hl₀ : 0 ≤ l := (by norm_num : (0 : ℝ) ≤ 1).trans hl
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ c * l := by
    have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * Real.pi ^ 2 by positivity)
    exact h.trans_eq (by unfold c l; ring)
  have hp : (1 + a) ^ p ≤ ((1 + c) * l) ^ p :=
    pow_le_pow_left₀ (by positivity) (by nlinarith only [ha', hl]) _
  have hlogP : l ^ p ≤ (n : ℝ) ^ θ := by
    change ‖l ^ (p : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ θ‖ at hGrowthN
    rw [Real.rpow_natCast, one_mul, Real.norm_of_nonneg (pow_nonneg hl₀ _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)] at hGrowthN
    exact hGrowthN
  have hExp : Real.exp (a * S ^ 2) ≤ (n : ℝ) ^ g := by
    rw [Real.rpow_def_of_pos hn' g, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right ha' (sq_nonneg S)
    exact h.trans_eq (by unfold g l; ring)
  calc
    _ ≤ B * (1 + a) ^ p * Real.exp (a * S ^ 2) := hKernel v
    _ ≤ B * (((1 + c) * l) ^ p) * (n : ℝ) ^ g := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hp hB) hExp (Real.exp_pos _).le
      positivity
    _ = B * (1 + c) ^ p * (l ^ p * (n : ℝ) ^ g) := by rw [mul_pow]; ring
    _ ≤ B * (1 + c) ^ p * ((n : ℝ) ^ θ * (n : ℝ) ^ g) := by
      gcongr
    _ = _ := by rw [← Real.rpow_add hn', show θ + g = η by unfold θ; ring]

/-- The actual GOE band comparison gives a power rate after localized inversion
when the comparison and characteristic errors fit the displayed exponent budget. -/
theorem exists_eventually_norm_shiftFourierEval_sub_translate_le_of_goeBandComparison_rates {k : ℕ}
    {δ ρ η : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (_hρ : 0 < ρ) (hRate : ρ + η ≤ 1 / 4)
    {Q : (Fin (k + 1) → ℝ) → ℂ} (hQ : ContDiff ℝ ∞ Q) (hQC : HasCompactSupport Q)
    {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχC : HasCompactSupport χ)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) {S V : ℝ} (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hBand : tsupport κ ⊆ Icc (-S) S) (hEta : 2 * Real.pi ^ 2 * V * S ^ 2 < η)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      let γ := (k + 1 : ℕ) * δ
      let R := (n : ℝ) ^ (δ / 2)
      ∀ {q : ℝ → ℂ}, Integrable q → (∫ ξ, ‖q ξ‖) ≤ A * (n : ℝ) ^ γ →
      (∀ᵐ ξ ∂volume, q ξ = 0 ∨ κ ξ = 1) →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) (b s h : ℝ),
      (v : ℝ) ≤ V * Real.log n → |s - b| + R + |h| ≤ 5 * R →
      (∀ t : ℝ, |t| ≤ 5 * R →
        ‖(∫ y, shiftFourierEval q (t + y) ∂μ) -
          goeUnfoldedFactorialExpectation (goeCentralLabelTuples n k ⌊(n : ℝ) ^ δ⌋₊)
            (goeFourierBandTupleTest Q χ) t‖ ≤ B * (n : ℝ) ^ (-(ρ + η))) →
      (∀ᵐ ξ ∂volume, q ξ = 0 ∨
        ‖charFun μ (2 * Real.pi * ξ) - charFun (gaussianReal b v) (2 * Real.pi * ξ)‖ ≤
          D * (n : ℝ) ^ (-(ρ + η + γ))) →
      ‖shiftFourierEval q (s + h) - shiftFourierEval q s‖ ≤ C * (n : ℝ) ^ (-ρ) := by
  let γ := (k + 1 : ℕ) * δ
  have hκC : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset isClosed_closure hBand
  obtain ⟨m, hm⟩ := exists_nat_ge ((ρ + η + γ) / (δ / 2))
  have hM : ρ + η + γ ≤ (δ / 2) * (m : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < δ / 2)).mp hm
  obtain ⟨Cgoe, hCgoe, hInverse⟩ :=
    exists_eventually_norm_shiftFourierEval_sub_translate_le_of_goeBandComparison hδ hδ' hQ hQC hχ hχC
  obtain ⟨C₀, hC₀, hK₀⟩ :=
    exists_eventually_integral_abs_pow_mul_shiftInverseHeatKernel_le_of_log_variance hκ hS hV hBand hEta 0
  obtain ⟨Cₘ, hCₘ, hKₘ⟩ :=
    exists_eventually_integral_abs_pow_mul_shiftInverseHeatKernel_le_of_log_variance hκ hS hV hBand hEta m
  let E := Cgoe + 2 * B + 2 * D * A
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨E * C₀ + 2 * A * Cₘ, by positivity, ?_⟩
  filter_upwards [hInverse, hK₀, hKₘ, eventually_gt_atTop (0 : ℕ)] with n hI h0 hm' hn
  intro _ R q hq hNorm hCut μ _ v b s h hv hWindow hCompare hChar
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : 0 < R := Real.rpow_pos_of_pos hn' _
  let L := ∫ ξ, ‖q ξ‖
  let a := B * (n : ℝ) ^ (-(ρ + η))
  let c := D * (n : ℝ) ^ (-(ρ + η + γ))
  let K := shiftInverseHeatKernel v κ
  let M₀ := ∫ y, ‖K y‖
  let Mₘ := ∫ y, |y| ^ m * ‖K y‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hM₀ : 0 ≤ M₀ := integral_nonneg fun _ => norm_nonneg _
  have hMₘ : 0 ≤ Mₘ := integral_nonneg fun _ => by positivity
  have h0' : M₀ ≤ C₀ * (n : ℝ) ^ η := by
    simpa only [pow_zero, one_mul, M₀, K] using h0 v hv
  have hK' : Mₘ ≤ Cₘ * (n : ℝ) ^ η := hm' v hv
  have hi := hI hq hκC hκ hCut μ v b s h hR hWindow m hCompare hChar
  have hPow (a b : ℝ) : (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b) := (Real.rpow_add hn' a b).symm
  have hG : Cgoe * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Cgoe * (n : ℝ) ^ (-(ρ + η)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg hRate)) hCgoe
  have hC : 2 * c * L ≤ (2 * D * A) * (n : ℝ) ^ (-(ρ + η)) := by
    refine (mul_le_mul_of_nonneg_left hNorm (show 0 ≤ 2 * c by unfold c; positivity)).trans_eq ?_
    calc
      _ = (2 * D * A) * ((n : ℝ) ^ (-(ρ + η + γ)) * (n : ℝ) ^ γ) := by unfold c; ring
      _ = _ := by rw [hPow, show -(ρ + η + γ) + γ = -(ρ + η) by ring]
  have hNear : (Cgoe * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * a + 2 * c * L) * M₀ ≤
      E * C₀ * (n : ℝ) ^ (-ρ) := by
    have hSum : Cgoe * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * a + 2 * c * L ≤ E * (n : ℝ) ^ (-(ρ + η)) := by
      refine (add_le_add (add_le_add hG le_rfl) hC).trans_eq ?_
      unfold E a
      ring
    refine (mul_le_mul hSum h0' hM₀ (by positivity)).trans_eq ?_
    calc
      _ = E * C₀ * ((n : ℝ) ^ (-(ρ + η)) * (n : ℝ) ^ η) := by ring
      _ = _ := by rw [hPow, show -(ρ + η) + η = -ρ by ring]
  have hFar : (2 * L) / R ^ m * Mₘ ≤ (2 * A * Cₘ) * (n : ℝ) ^ (-ρ) := by
    have hPowR : R ^ m = (n : ℝ) ^ ((δ / 2) * (m : ℝ)) := by
      change ((n : ℝ) ^ (δ / 2)) ^ m = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    have hNorm' : (2 * L) / R ^ m ≤ (2 * A * (n : ℝ) ^ γ) / R ^ m := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hR.le _)
      have h := mul_le_mul_of_nonneg_left hNorm (by norm_num : (0 : ℝ) ≤ 2)
      exact h.trans_eq (by ring)
    refine (mul_le_mul hNorm' hK' hMₘ (by positivity)).trans ?_
    calc
      _ = (2 * A * Cₘ) * (((n : ℝ) ^ γ * (n : ℝ) ^ η) / R ^ m) := by ring
      _ = (2 * A * Cₘ) * (n : ℝ) ^ (γ + η - (δ / 2) * (m : ℝ)) := by
        rw [hPowR, hPow, ← Real.rpow_sub hn']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁
        (by linarith only [hM])) (by positivity)
  refine hi.trans ?_
  change (Cgoe * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 2 * a + 2 * c * L) * M₀ +
    (2 * L) / R ^ m * Mₘ ≤ (E * C₀ + 2 * A * Cₘ) * (n : ℝ) ^ (-ρ)
  exact (add_le_add hNear hFar).trans_eq (by ring)

end LevyProbe
