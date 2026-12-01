module

public import Gaussian.CauchyGeneratorEnvelope
public import Gaussian.TruncatedCauchyPowerTail
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Power-law smallness of the time derivative far from the cutoff. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace LevyProbe

/-- The cutoff generator at `x` only needs a second derivative bound on the
interval of points reachable from `x` by a single cutoff jump. -/
theorem abs_truncatedCauchySymmetricGenerator_le_of_local_second_deriv {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (density cutoff : ℝ≥0) {x M : ℝ}
    (hSecond : ∀ y ∈ Icc (x-(cutoff : ℝ)) (x+(cutoff : ℝ)), |iteratedDeriv 2 f y| ≤ M) :
    |truncatedCauchySymmetricGenerator density cutoff f x| ≤
      2*(density : ℝ)*(cutoff : ℝ)*M := by
  let η : ℝ := cutoff
  let g (z : ℝ) := (f (x+z)+f (x-z)-2*f x)/z^2
  have hNorm (z : ℝ) (hz : z ∈ Ioc 0 η) : ‖g z‖ ≤ 2*M := by
    have hLocal (y : ℝ) (hy : y ∈ Icc (x-z) (x+z)) : |iteratedDeriv 2 f y| ≤ M :=
      hSecond y ⟨(sub_le_sub_left hz.2 x).trans hy.1, hy.2.trans (add_le_add_right hz.2 x)⟩
    have hZ : 0 < z^2 := sq_pos_of_pos hz.1
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hZ]
    exact (div_le_iff₀ hZ).mpr (abs_symmetric_second_difference_le hf hz.1 hLocal)
  have hFinite : volume (Ioc 0 η) < ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hIntegral : |∫ z in Ioc 0 η, g z| ≤ 2*M*η := by
    have h := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) hFinite
      ((ae_restrict_mem measurableSet_Ioc).mono hNorm)
    rwa [Real.norm_eq_abs, Real.volume_real_Ioc_of_le cutoff.coe_nonneg, sub_zero] at h
  rw [truncatedCauchySymmetricGenerator, abs_mul, abs_of_nonneg density.coe_nonneg]
  change (density : ℝ)*|∫ z in Ioc 0 η, g z| ≤ _
  exact (mul_le_mul_of_nonneg_left hIntegral density.coe_nonneg).trans_eq (by ring)

/-- `universalityperturbation2`: the time derivative is rapidly decreasing
outside the far spatial window, as used after LSY v4 (3.120). The additional
cutoff in the distance accounts for all spatial points sampled by the generator. -/
theorem exists_abs_deriv_time_truncatedCauchyLebesgueDensity_le_power_tail
    {density : ℝ≥0} (hDensity : 0 < density) {ε : ℝ} (hε : 0 < ε) (D₁ D₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ) (time cutoff : ℝ≥0) (x : ℝ), 1 ≤ N →
      N^(-D₁) ≤ (time : ℝ) → time ≤ cutoff → cutoff ≤ 1 →
      (1+N^ε)*(cutoff : ℝ) ≤ |x| →
      |deriv (fun t : ℝ => truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff x) time| ≤
        C*N^(-D₂) := by
  obtain ⟨B, hB, hPower⟩ := exists_abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_power_tail
    hDensity hε D₁ D₂ 2
  have hρ : 0 < (density : ℝ) := hDensity
  refine ⟨2*(density : ℝ)*B, by positivity, ?_⟩
  intro N time cutoff x hN hLower hTimeCutoff hCutoffLe hFar
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have ht : 0 < (time : ℝ) := (Real.rpow_pos_of_pos hN' _).trans_le hLower
  have hTime : 0 < time := ht
  have hCutoff : 0 < cutoff := hTime.trans_le hTimeCutoff
  have hCutoffLe' : (cutoff : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hCutoffLe
  let p := truncatedCauchyLebesgueDensity time density cutoff
  have hpSmooth : ContDiff ℝ 2 p :=
    (contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff).of_le (by simp)
  have hLocal (y : ℝ) (hy : y ∈ Icc (x-(cutoff : ℝ)) (x+(cutoff : ℝ))) :
      |iteratedDeriv 2 p y| ≤ B*N^(-D₂) := by
    have hDist : |x-y| ≤ (cutoff : ℝ) :=
      abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hNear : |x| ≤ |y| + (cutoff : ℝ) := calc
      _ = |y+(x-y)| := by rw [show y+(x-y) = x by ring]
      _ ≤ |y|+|x-y| := abs_add_le _ _
      _ ≤ _ := add_le_add_right hDist _
    apply hPower N time cutoff y hN hLower hTimeCutoff hCutoffLe
    linarith only [hNear, hFar, add_mul (1 : ℝ) (N^ε) (cutoff : ℝ)]
  have hExact := hasDerivAt_truncatedCauchyLebesgueDensity ht hDensity hCutoff x
  rw [hExact.deriv, Real.toNNReal_coe]
  refine (abs_truncatedCauchySymmetricGenerator_le_of_local_second_deriv hpSmooth
    density cutoff hLocal).trans ?_
  calc
    _ ≤ 2*(density : ℝ)*1*(B*N^(-D₂)) := by gcongr
    _ = _ := by ring

end LevyProbe
