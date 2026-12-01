module

public import Gaussian.ShiftPrimitiveComparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! The support and power-scale error of the finite mesoscopic primitive comparison. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- A reference point outside the cutoff radius plus the two displacement
bounds contributes zero to the primitive increment. -/
theorem cutoffShiftPrimitive_sub_eq_zero_of_far_reference {χ p : ℝ → ℝ}
    (hχ : Continuous χ) (hp : Continuous p) {x a r radius : ℝ}
    (hSupport : ∀ u, radius < |u| → χ u = 0)
    (hFar : radius+|a-r|+|x-a| < |r|) :
    cutoffShiftPrimitive χ p x-cutoffShiftPrimitive χ p a = 0 := by
  apply cutoffShiftPrimitive_sub_eq_zero_of_slope_eq_zero hχ hp
  intro u hu
  have hWithin : |u-a| ≤ |x-a| := abs_sub_left_of_mem_uIcc hu
  have hDistance : |r| ≤ |a-r|+|x-a|+|u| := calc
    _ = |(r-a)+(a-u)+u| := by congr 1; ring
    _ ≤ |(r-a)+(a-u)|+|u| := abs_add_le _ _
    _ ≤ |r-a|+|a-u|+|u| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by
      rw [abs_sub_comm r a, abs_sub_comm a u]
      exact add_le_add_left (add_le_add_right hWithin _) _
  rw [hSupport u (by linarith only [hFar, hDistance]), zero_mul]

/-- Uniform displacement and slope bounds turn the primitive comparison
into a cardinality times a quadratic displacement error. -/
theorem abs_sum_cutoffShiftPrimitive_diff_sub_sampledLinear_le_uniform {ι : Type*}
    (sites : Finset ι) {χ p : ℝ → ℝ} {Lip : ℝ≥0}
    (hχ : Continuous χ) (hp : Continuous p) (hSlope : LipschitzWith Lip (fun u => χ u*p u))
    (x y a b r : ι → ℝ) {D R H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hDisp : ∀ j ∈ sites, |x j-a j| ≤ D ∧ |y j-b j| ≤ D ∧ |a j-r j| ≤ D ∧ |b j-r j| ≤ D)
    (hRefs : ∀ j ∈ sites, |a j-b j| ≤ R) (hHeight : ∀ j ∈ sites, |χ (r j)*p (r j)| ≤ H) :
    |(∑ j ∈ sites, ((cutoffShiftPrimitive χ p (x j)-cutoffShiftPrimitive χ p (a j))-
        (cutoffShiftPrimitive χ p (y j)-cutoffShiftPrimitive χ p (b j))))-
      (∑ j ∈ sites, (χ (r j)*p (r j))*(x j-y j))| ≤
      (sites.card : ℝ)*(4*(Lip : ℝ)*D^2+H*R) := by
  refine (abs_sum_cutoffShiftPrimitive_diff_sub_sampledLinear_le sites hχ hp hSlope x y a b r).trans ?_
  calc
    _ ≤ ∑ j ∈ sites, (4*(Lip : ℝ)*D^2+H*R) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hxa, hyb, har, hbr⟩ := hDisp j hj
      have hX : (Lip : ℝ)*(|a j-r j|+|x j-a j|)*|x j-a j| ≤ (Lip : ℝ)*(D+D)*D := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add har hxa) Lip.coe_nonneg)
          hxa (abs_nonneg _) (by positivity)
      have hY : (Lip : ℝ)*(|b j-r j|+|y j-b j|)*|y j-b j| ≤ (Lip : ℝ)*(D+D)*D := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hbr hyb) Lip.coe_nonneg)
          hyb (abs_nonneg _) (by positivity)
      have hAB := mul_le_mul (hHeight j hj) (hRefs j hj) (abs_nonneg _) hH
      exact (add_le_add (add_le_add hX hY) hAB).trans_eq (by ring)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- `universalityperturbation2`: the two-primitive error in LSY v4 (7.11)
has explicit powers after substituting the local cardinality, displacement
and reference-mismatch scales. -/
theorem abs_sum_cutoffShiftPrimitive_diff_sub_sampledLinear_le_power {ι : Type*}
    (sites : Finset ι) {χ p : ℝ → ℝ} {Lip : ℝ≥0}
    (hχ : Continuous χ) (hp : Continuous p) (hSlope : LipschitzWith Lip (fun u => χ u*p u))
    (x y a b r : ι → ℝ) {N ω κ ε μ B D R C₀ C₁ : ℝ}
    (hN : 0 < N) (hB : 0 ≤ B) (hD : 0 ≤ D) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀)
    (hCard : (sites.card : ℝ) ≤ B*N^(ω+κ))
    (hLip : (Lip : ℝ) ≤ C₁/(N^(ω-1))^2)
    (hHeight : ∀ j ∈ sites, |χ (r j)*p (r j)| ≤ C₀/N^(ω-1))
    (hDisp : ∀ j ∈ sites, |x j-a j| ≤ D*N^(ε-1) ∧ |y j-b j| ≤ D*N^(ε-1) ∧
      |a j-r j| ≤ D*N^(ε-1) ∧ |b j-r j| ≤ D*N^(ε-1))
    (hRefs : ∀ j ∈ sites, |a j-b j| ≤ R*N^(-1-μ)) :
    |(∑ j ∈ sites, ((cutoffShiftPrimitive χ p (x j)-cutoffShiftPrimitive χ p (a j))-
        (cutoffShiftPrimitive χ p (y j)-cutoffShiftPrimitive χ p (b j))))-
      (∑ j ∈ sites, (χ (r j)*p (r j))*(x j-y j))| ≤
      4*B*C₁*D^2*N^(κ+2*ε-ω)+B*C₀*R*N^(κ-μ) := by
  let t := N^(ω-1)
  let X := N^(ε-1)
  let Y := N^(ω+κ)
  let Z := N^(-1-μ)
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have hX : 0 < X := Real.rpow_pos_of_pos hN _
  have hY : 0 < Y := Real.rpow_pos_of_pos hN _
  have hZ : 0 < Z := Real.rpow_pos_of_pos hN _
  have hUniform := abs_sum_cutoffShiftPrimitive_diff_sub_sampledLinear_le_uniform
    sites hχ hp hSlope x y a b r (D := D*X) (R := R*Z) (H := C₀/t)
    (by positivity) (by positivity) hDisp hRefs hHeight
  have hFirstPower : Y*(X^2/t^2) = N^(κ+2*ε-ω) := by
    dsimp only [t, X, Y]
    rw [← div_pow, ← Real.rpow_sub hN, ← Real.rpow_mul_natCast hN.le, Nat.cast_ofNat, ← Real.rpow_add hN]
    congr 1
    ring
  have hSecondPower : Y*(Z/t) = N^(κ-μ) := by
    dsimp only [t, Y, Z]
    rw [← Real.rpow_sub hN, ← Real.rpow_add hN]
    congr 1
    ring
  refine hUniform.trans ?_
  calc
    _ ≤ (B*Y)*(4*(C₁/t^2)*(D*X)^2+(C₀/t)*(R*Z)) := by
      have hSum : 4*(Lip : ℝ)*(D*X)^2+(C₀/t)*(R*Z) ≤ 4*(C₁/t^2)*(D*X)^2+(C₀/t)*(R*Z) := by
        gcongr
      exact mul_le_mul hCard hSum (by positivity) (by positivity)
    _ = 4*B*C₁*D^2*(Y*(X^2/t^2))+B*C₀*R*(Y*(Z/t)) := by ring
    _ = _ := by rw [hFirstPower, hSecondPower]

/-- The powers in the finite primitive error decay under the support and
rigidity scales used in LSY v4, Section 7.1. -/
theorem shiftPrimitive_lsy_error_powers_le {N ω₀ ω₁ ε : ℝ}
    (hN : 1 ≤ N) (hω₁ : 0 < ω₁) (hTime : ω₁ < ω₀/2) (hε : ε ≤ ω₁/100) :
    N^(ω₁/150+2*ε-ω₁)+N^(ω₁/150-ω₀/10) ≤ 2*N^(-ω₁/6) := by
  have hFirst : N^(ω₁/150+2*ε-ω₁) ≤ N^(-ω₁/6) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hε, hω₁])
  have hSecond : N^(ω₁/150-ω₀/10) ≤ N^(-ω₁/6) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hTime, hω₁])
  exact (add_le_add hFirst hSecond).trans_eq (by ring)

end LevyProbe
