module

public import Gaussian.DeformedShiftVarianceContourBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Same-height control of the filled physical Stieltjes quotient by the
native derivative bound, including its diagonal value. -/

@[expose] public section
noncomputable section

open Set

namespace LevyProbe

theorem norm_deriv_deformedFreeStieltjesComplex_le_of_response
    {n : ℕ} (u : UpperEntries n) {t : ℝ} (ht : 0 < t) {A : ℝ} {z : ℂ}
    (hA : ‖1+(t:ℂ)*deriv (deformedFreeStieltjesComplex u t) z‖ ≤ A) :
    ‖deriv (deformedFreeStieltjesComplex u t) z‖ ≤ (A+1)/t := by
  apply (le_div_iff₀ ht).mpr
  have h := norm_sub_le (1+(t:ℂ)*deriv (deformedFreeStieltjesComplex u t) z) 1
  rw [show 1+(t:ℂ)*deriv (deformedFreeStieltjesComplex u t) z-1 =
    (t:ℂ)*deriv (deformedFreeStieltjesComplex u t) z by ring,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ht.le,norm_one] at h
  simpa only [mul_comm] using h.trans (add_le_add hA le_rfl)

theorem norm_deformedShiftFreeDividedDifference_same_height_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t ℓ r y L x x' : ℝ}
    (ht : 0 < t) (hy : y ≠ 0) (hx : x ∈ Icc ℓ r) (hx' : x' ∈ Icc ℓ r)
    (hD : ∀ s ∈ Icc ℓ r,
      ‖deriv (deformedFreeStieltjesComplex u t) ((s:ℂ)+(y:ℂ)*Complex.I)‖ ≤ L) :
    ‖deformedShiftFreeDividedDifference u t ((x:ℂ)+(y:ℂ)*Complex.I)
      ((x':ℂ)+(y:ℂ)*Complex.I)‖ ≤ L := by
  let z (s : ℝ) := (s:ℂ)+(y:ℂ)*Complex.I
  let m := deformedFreeStieltjesComplex u t
  let f := m ∘ z
  have hZ (s : ℝ) : (z s).im ≠ 0 := by simpa [z,Complex.mul_im] using hy
  have hDiff (s : ℝ) : HasDerivAt f (deriv m (z s)) s := by
    have hz : HasDerivAt z 1 s := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_id s)).add_const _
    have hM := (differentiableAt_deformedFreeStieltjesComplex hn u ht (hZ s)).hasDerivAt
    have h := (hM.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hz
    simpa only [f,m,ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul] using h
  change ‖deformedShiftFreeDividedDifference u t (z x) (z x')‖ ≤ L
  by_cases hEq : z x = z x'
  · rw [← hEq,deformedShiftFreeDividedDifference_self]
    exact hD x hx
  have hGap : z x-z x' = ((x-x':ℝ):ℂ) := by unfold z; push_cast; ring
  rw [deformedShiftFreeDividedDifference_of_ne u t hEq,norm_div]
  apply (div_le_iff₀ (norm_sub_pos_iff.mpr hEq)).mpr
  rw [hGap,Complex.norm_real]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hDiff s).differentiableAt)
    (fun s hs => by rw [(hDiff s).deriv]; exact hD s hs) (convex_Icc ℓ r) hx' hx

end LevyProbe
