module

public import Limiting.AngularProfileRegularity
public import Limiting.WeightedGaussianAngularTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Weighted concentration for the Gaussian-marked frozen resolvent coefficients. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real Topology

namespace LevyProbe

private theorem eventually_log_four_rate_le {s : ℝ} (hs : s < 1) :
    ∀ᶠ N : ℕ in atTop, (Real.log N) ^ 4 / Real.sqrt N ≤ (Real.log N / Real.sqrt N) ^ s := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_rpow_atTop (s := (1 - s) / 2) (4 - s)
    (by linarith)).comp_tendsto hN).bound (c := 1) zero_lt_one
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with N hN' h₂
  have hR : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) h₂)
  have hPos : 0 < (N : ℝ) := zero_lt_one.trans hR
  have hLog : 0 < Real.log (N : ℝ) := Real.log_pos hR
  have hBase : (Real.log (N : ℝ)) ^ (4 - s) ≤ (N : ℝ) ^ ((1 - s) / 2) := by
    simpa only [Function.comp_apply, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hLog.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hPos.le _)] using hN'
  have hMul := mul_le_mul_of_nonneg_left hBase (Real.rpow_nonneg hLog.le s)
  rw [← Real.rpow_add hLog, show s + (4 - s) = 4 by ring] at hMul
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hPos)).mpr
  rw [← Real.rpow_natCast]
  calc
    _ ≤ (Real.log (N : ℝ)) ^ s * (N : ℝ) ^ ((1 - s) / 2) := hMul
    _ = (Real.log (N : ℝ) / Real.sqrt N) ^ s * Real.sqrt N := by
      rw [Real.div_rpow hLog.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hPos.le,
        show (1 - s) / 2 = 1 / 2 - (1 / 2) * s by ring, Real.rpow_sub hPos]
      ring

/-- The weighted Gaussian estimate for deterministic frozen coefficients with the same
all-size rate and exceptional-probability scale as the conditional manuscript statement. -/
theorem exists_frozenGaussianAngularConcentration {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) (hsP : s < α / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] {N : ℕ}, 2 ≤ N → Fintype.card ι ≤ N →
      ∀ {η : ℝ}, 0 < η → ∀ A : ι → AngularHalfPlane, (∀ j, ‖(A j : ℂ)‖ ≤ η⁻¹) →
      let p := α / 2
      let F (j : ι) := angularWeightedProfilePair (p := p) (r := 1 - p + s)
        (half_pos hα.1) (by have h : α < 2 := hα.2; dsimp [p]; linarith)
        (by have h : α < 2 := hα.2; dsimp [p]; linarith) (by linarith) (A j)
      (Measure.pi (fun _ : ι => gaussianReal 0 1)).real {g |
        C * (Real.log N / Real.sqrt N) ^ s * η ^ (-p) <
          ‖angularWeightedAverage N F (fun j => (centeredGaussianPower α (g j) : ℂ))‖} ≤
        C * (Real.sqrt N / Real.log N) * Real.exp (-(Real.log N)^2 / C) := by
  let p := α / 2
  let m := ∫ y : ℝ, |y| ^ α ∂gaussianReal 0 1
  have hp : 0 < p := half_pos hα.1
  have hp₁ : p < 1 := by dsimp [p]; linarith [hα.2]
  have hs₁ : s < 1 := hsP.trans hp₁
  have hm : 0 ≤ m := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg y) _
  have hLog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((eventually_log_four_rate_le hs₁).and (hLog.eventually_ge_atTop 2))
  let K := 4 + 20 * (2 * m + 2)
  let C := 6560 + K + 2 * Real.exp 1 + (Real.log N₀) ^ 2
  have hC : 0 < C := by dsimp [C, K]; positivity
  have hC0 : K ≤ C := by dsimp [C]; linarith [Real.exp_pos 1, sq_nonneg (Real.log N₀)]
  have hC1 : 6560 ≤ C := by dsimp [C, K]; linarith [Real.exp_pos 1, sq_nonneg (Real.log N₀)]
  have hC2 : 44 ≤ C := by linarith
  have hC3 : 2 * Real.exp 1 ≤ C := by dsimp [C, K]; linarith [sq_nonneg (Real.log N₀)]
  have hC4 : (Real.log N₀) ^ 2 ≤ C := by dsimp [C, K]; linarith [Real.exp_pos 1]
  refine ⟨C, hC, ?_⟩
  intro ι _ N hN₂ hDim η hη A hA
  dsimp only
  let F (j : ι) := angularWeightedProfilePair (p := p) (r := 1 - p + s)
    hp hp₁ (by linarith) (by linarith) (A j)
  let P := Measure.pi (fun _ : ι => gaussianReal 0 1)
  let v := Real.log N / Real.sqrt N
  let R := Real.sqrt N / Real.log N
  let W := η ^ (-p)
  let B := 2 * W
  let H := 20 * W
  let M := ⌈R⌉₊
  have hN : 0 < N := zero_lt_two.trans_le hN₂
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hSqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNreal
  have hLogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hN₂))
  have hR : 0 < R := div_pos hSqrt hLogN
  have hv : 0 < v := div_pos hLogN hSqrt
  have hRL : R = v⁻¹ := by simp [R, v, inv_div]
  have hLog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have h := Real.log_le_rpow_div hNreal.le (show 0 < (1 / 2 : ℝ) by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith
  have hRlow : 1 / 2 ≤ R := (le_div_iff₀ hLogN).mpr (by linarith)
  have hv₂ : v ≤ 2 := (div_le_iff₀ hSqrt).mpr hLog_le
  have hW : 0 < W := Real.rpow_pos_of_pos hη _
  have hBias (j : ι) : ‖(A j : ℂ)‖ ^ p ≤ W := by
    have ht := Real.rpow_le_rpow (norm_nonneg _) (hA j) hp.le
    rw [Real.inv_rpow hη.le, ← Real.rpow_neg hη.le] at ht
    exact ht
  change P.real {g | C * v ^ s * W <
      ‖angularWeightedAverage N F (fun j => (centeredGaussianPower α (g j) : ℂ))‖} ≤
    C * R * Real.exp (-(Real.log N)^2 / C)
  by_cases hLarge : N₀ ≤ N
  · have hLN := (hN₀ N hLarge).1
    have hLg := (hN₀ N hLarge).2
    have hM : 0 < M := Nat.one_le_ceil_iff.mpr hR
    have hF (j : ι) : ‖F j‖ ≤ B := by
      have h := norm_angularWeightedProfilePair_le hp hp₁ (r := 1 - p + s) (by linarith) (by linarith) (A j)
      exact h.trans (mul_le_mul (max_le (by norm_num) (by linarith)) (hBias j)
        (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num))
    have hV (j : ι) (x y : AngularSegment) :
        ‖(F j).1 x - (F j).1 y‖ ≤ H * |(x : ℝ) - (y : ℝ)| ^ s := by
      have h := norm_angularPowerProfile_sub_angle_le hp hp₁ hs hsP.le (A j).property x.property y.property
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul (show (8 : ℝ) ≤ 20 by norm_num) (hBias j)
        (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)) (Real.rpow_nonneg (abs_nonneg _) _))
    have hD (j : ι) (x y : AngularSegment) :
        ‖(F j).2 x - (F j).2 y‖ ≤ H * |(x : ℝ) - (y : ℝ)| ^ s := by
      have h := norm_angularWeightedPowerDerivative_sub_angle_le hp hp₁ hs hsP (A j).property x.property y.property
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul (show 20 * p ≤ 20 by linarith) (hBias j)
        (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)) (Real.rpow_nonneg (abs_nonneg _) _))
    have hTail := measureReal_weightedGaussianAngularAverage_grid_tail_le hα (show 0 < B by positivity)
      (show 0 ≤ H by positivity) hs.le hN hDim hLg hM F hF hV hD
    dsimp only at hTail
    have hMesh : (M : ℝ)⁻¹ ≤ v := by
      calc
        _ ≤ R⁻¹ := (inv_le_inv₀ (Nat.cast_pos.mpr hM) hR).mpr (Nat.le_ceil R)
        _ = _ := by rw [hRL, inv_inv]
    have hSize : (M : ℝ) + 1 ≤ 5 * R := by
      have h := (Nat.ceil_lt_add_one hR.le).le
      change (M : ℝ) ≤ R + 1 at h
      linarith
    have hPow : v ^ s ≤ 2 :=
      (Real.rpow_le_rpow hv.le hv₂ hs.le).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hs₁.le).trans_eq (Real.rpow_one _))
    have hT : 2 * m + (Real.log N) ^ 4 / Real.sqrt N ≤ 2 * m + 2 :=
      add_le_add_right (hLN.trans hPow) _
    have hThreshold :
        2 * (B * ((Real.log N) ^ 4 / Real.sqrt N)) +
          (H * (2 * m + (Real.log N) ^ 4 / Real.sqrt N)) * ((M : ℝ)⁻¹) ^ s ≤ C * v ^ s * W := by
      calc
        _ ≤ 2 * (B * v ^ s) + (H * (2 * m + 2)) * v ^ s := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLN (by positivity)) (by norm_num)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hT (by positivity))
              (Real.rpow_le_rpow (inv_nonneg.mpr (Nat.cast_nonneg _)) hMesh hs.le)
              (Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) (by positivity)
        _ = K * v ^ s * W := by unfold B H K; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0 (Real.rpow_nonneg hv.le _)) hW.le
    have hSub : {g : ι → ℝ | C * v ^ s * W < ‖angularWeightedAverage N F
        (fun j => (centeredGaussianPower α (g j) : ℂ))‖} ⊆
        {g : ι → ℝ | 2 * (B * ((Real.log N) ^ 4 / Real.sqrt N)) +
          (H * (2 * m + (Real.log N) ^ 4 / Real.sqrt N)) * ((M : ℝ)⁻¹) ^ s <
          ‖angularWeightedAverage N F (fun j => (centeredGaussianPower α (g j) : ℂ))‖} := by
      intro g hg
      exact hThreshold.trans_lt hg
    refine (measureReal_mono hSub).trans (hTail.trans ?_)
    have hE : Real.exp (-(Real.log N)^2 / 6560) ≤ Real.exp (-(Real.log N)^2 / C) := by
      apply Real.exp_le_exp.mpr
      simp only [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hC1
    have hCoeff : 2 + 8 * ((M : ℝ) + 1) ≤ C * R := by
      have h₁ : 2 + 8 * ((M : ℝ) + 1) ≤ 44 * R := by linarith
      exact h₁.trans (mul_le_mul_of_nonneg_right hC2 hR.le)
    exact mul_le_mul hCoeff hE (Real.exp_pos _).le (mul_nonneg hC.le hR.le)
  · have hNlt : N < N₀ := lt_of_not_ge hLarge
    have hn₀ : (N : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hNlt.le
    have hL0 : Real.log (N : ℝ) ≤ Real.log (N₀ : ℝ) := Real.log_le_log hNreal hn₀
    have hL2 : (Real.log (N : ℝ)) ^ 2 ≤ C :=
      (pow_le_pow_left₀ hLogN.le hL0 2).trans hC4
    have hE : Real.exp (-1) ≤ Real.exp (-(Real.log N)^2 / C) := by
      apply Real.exp_le_exp.mpr
      simp only [neg_div, neg_le_neg_iff]
      exact (div_le_one hC).2 hL2
    have hCoef : Real.exp 1 ≤ C * R := by
      have h := mul_le_mul hC3 hRlow (by norm_num : 0 ≤ (1 / 2 : ℝ)) hC.le
      linarith
    calc
      _ ≤ 1 := measureReal_le_one
      _ = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul hCoef hE (Real.exp_pos _).le (mul_nonneg hC.le hR.le)

end LevyProbe
