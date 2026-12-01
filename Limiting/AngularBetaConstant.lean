module

public import Limiting.AngularNormalizedOperator
public import Limiting.AngularTransformCongruence
public import Limiting.AngularZeroSeed

/-! The constant mode of the exact angular beta operator. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

theorem angularBetaOperator_one {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) {x : ℝ} (hx : x ∈ Icc 0 1) :
    angularBetaOperator β (fun _ => 1) x = ((Real.Gamma (1 - β) / (β * Real.Gamma β) : ℝ) : ℂ) := by
  let q := angularZeroSeedValue β
  let F : AngularProfilePair := (ContinuousMap.const _ (q : ℂ), ContinuousMap.const _ 0)
  let u := normalizedAngularDirection x
  have hq : 0 < q := angularZeroSeedValue_pos hβ hβ₁
  have hq₀ : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hF (v : AngularSegment) : 0 < (F.1 v).re := by simpa [F] using hq
  have h₁ : 0 ≤ u.re := hx.1
  have h₂ : 0 ≤ u.im := sub_nonneg.mpr hx.2
  have hSum : u.re + u.im = 1 := by change x + (1 - x) = 1; ring
  have hSeed := angularUpsilonTransform_angularZeroSeed hβ hβ₁ h₁ h₂ (by rw [hSum]; norm_num)
  have hExt (v : ℂ) (hv : 0 < v.re) (hw : 0 < v.im) :
      angularProfileHomogeneousExtension β F v = angularZeroSeed β v := by
    rw [angularProfileHomogeneousExtension, ite_eq_left ⟨hv.le, hw.le, add_pos hv hw⟩, angularZeroSeed]
    change (((v.re + v.im) ^ β : ℝ) : ℂ) * (q : ℂ) = _
    exact mul_comm _ _
  rw [← angularUpsilonTransform_congr_firstQuadrant h₁ h₂ hExt,
    angularUpsilonTransform_eq_angularBetaOperator hβ (by simp) F hF hx] at hSeed
  have hRadial : angularNormalizedRadial β (-Complex.I * 0) F = fun _ => (q : ℂ)⁻¹ := by
    funext v
    change angularRadialLayer β (q : ℂ) (angularPairing (-Complex.I * 0) (normalizedAngularDirection v)) = _
    have h0 : angularPairing (-Complex.I * 0) (normalizedAngularDirection v) = 0 := by
      simp [angularPairing]
    rw [h0]
    exact angularRadialLayer_zero hβ (by simpa using hq)
  rw [hRadial] at hSeed
  have hU : angularZeroSeed β u = (q : ℂ) := by
    rw [angularZeroSeed, hSum, Real.one_rpow, Complex.ofReal_one, mul_one]
  rw [hU] at hSeed
  have h := angularBetaOperator_scale β (fun _ => 1) ((q : ℂ)⁻¹) x
  simp only [mul_one] at h
  rw [h] at hSeed
  have hSq : q ^ 2 = Real.Gamma (1 - β) / (β * Real.Gamma β) :=
    Real.sq_sqrt (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (mul_nonneg hβ.le (Real.Gamma_pos_of_pos hβ).le))
  calc
    _ = (q : ℂ) * ((q : ℂ)⁻¹ * angularBetaOperator β (fun _ => 1) x) := by
      rw [← mul_assoc, mul_inv_cancel₀ hq₀, one_mul]
    _ = (q : ℂ) * (q : ℂ) := by rw [hSeed]
    _ = _ := by rw [← Complex.ofReal_mul, ← pow_two, hSq]

end LevyProbe
