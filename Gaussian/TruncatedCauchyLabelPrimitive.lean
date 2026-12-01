module

public import Gaussian.TruncatedCauchyLabelDensity
public import Gaussian.ShiftPrimitiveComparison
import Mathlib.Analysis.Calculus.MeanValue

/-! The cutoff primitive and its Lipschitz slope in label coordinates. -/

@[expose] public section

noncomputable section

open Set
open scoped NNReal Nat

namespace LevyProbe

/-- The primitive of the unfolded probability profile, evaluated at the
unfolded position, is the same as the primitive of the physical density with
the cutoff evaluated in unfolded coordinates. -/
theorem cutoffShiftPrimitive_truncatedCauchyLabelDensity_eq_physical
    {time density cutoff : ℝ≥0} (hDensity : 0 < density) (χ : ℝ → ℝ) (x : ℝ) :
    cutoffShiftPrimitive χ (truncatedCauchyLabelDensity time density cutoff) ((density : ℝ)*x) =
      cutoffShiftPrimitive (fun u => χ ((density : ℝ)*u))
        (truncatedCauchyLebesgueDensity time density cutoff) x := by
  let q := truncatedCauchyLabelDensity time density cutoff
  let p := truncatedCauchyLebesgueDensity time density cutoff
  let g (u : ℝ) := χ u*q u
  have hρ : 0 < (density : ℝ) := hDensity
  have hChange := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := x) g (density : ℝ)
  rw [mul_zero, smul_eq_mul] at hChange
  change (∫ u in 0..((density : ℝ)*x), g u) = ∫ u in 0..x, χ ((density : ℝ)*u)*p u
  rw [← hChange, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  change (density : ℝ)*(χ ((density : ℝ)*u)*((density : ℝ)⁻¹ * p (((density : ℝ)*u)/(density : ℝ)))) = _
  rw [mul_div_cancel_left₀ u hρ.ne']
  field_simp [hρ.ne']

/-- `universalityperturbation2`: multiplying the label density by a bounded
Lipschitz cutoff gives the slope bounds used in the primitive comparison
LSY v4 (7.11)–(7.13). Both constants depend only on the density. -/
theorem exists_truncatedCauchyLabelCutoffSlope_bounds {density : ℝ≥0} (hDensity : 0 < density) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (time cutoff : ℝ≥0) (χ : ℝ → ℝ) (K : ℝ≥0), 0 < time → time ≤ cutoff →
        LipschitzWith K χ → (∀ x, |χ x| ≤ 1) →
        (∀ x, |χ x*truncatedCauchyLabelDensity time density cutoff x| ≤ C₀/(time : ℝ)) ∧
          LipschitzWith (Real.toNNReal ((K : ℝ)*C₀/(time : ℝ)+C₁/(time : ℝ)^2))
            (fun x => χ x*truncatedCauchyLabelDensity time density cutoff x) := by
  obtain ⟨C₀, hC₀, hValue⟩ := exists_truncatedCauchyLabelDensity_le_time_profile hDensity
  let a := Real.pi*(density : ℝ)^2
  let C₁ := 3*Real.exp (2*(density : ℝ)*(Real.pi+1))*(1/a)*((a/Real.pi)*(1+(a^2)⁻¹))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₀, C₁, hC₀, hC₁, ?_⟩
  intro time cutoff χ K hTime hTimeCutoff hLip hCut
  let q := truncatedCauchyLabelDensity time density cutoff
  have ht : 0 < (time : ℝ) := hTime
  have hCutoff := hTime.trans_le hTimeCutoff
  have hNonneg := (truncatedCauchyLabelDensity_mass hTime hDensity hCutoff).1
  have hq (x : ℝ) : |q x| ≤ C₀/(time : ℝ) := by
    rw [abs_of_nonneg (hNonneg x)]
    calc
      _ ≤ C₀*(time : ℝ)/(x^2+(time : ℝ)^2) := hValue time cutoff x hTime hTimeCutoff
      _ ≤ C₀*(time : ℝ)/(time : ℝ)^2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht) (le_add_of_nonneg_left (sq_nonneg x))
      _ = _ := by field_simp [ht.ne']
  have hSlope (x : ℝ) : |deriv q x| ≤ C₁/(time : ℝ)^2 := by
    have h := abs_iteratedDeriv_truncatedCauchyLabelDensity_le_time_profile hTime hDensity hTimeCutoff 1 x
    dsimp only at h
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, pow_one] at h
    change |deriv q x| ≤ (C₁/(time : ℝ))*(time : ℝ)/(x^2+(time : ℝ)^2) at h
    rw [div_mul_cancel₀ _ ht.ne'] at h
    exact h.trans (div_le_div_of_nonneg_left hC₁.le (sq_pos_of_pos ht) (le_add_of_nonneg_left (sq_nonneg x)))
  have hDiff : Differentiable ℝ q :=
    (contDiff_truncatedCauchyLabelDensity hTime hDensity hCutoff).differentiable (by simp)
  have hChange (x y : ℝ) : |q x-q y| ≤ (C₁/(time : ℝ)^2)*|x-y| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun x _ => hDiff x) (fun x _ => by simpa only [Real.norm_eq_abs] using hSlope x)
      convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  constructor
  · intro x
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hCut x)).trans (hq x)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ (K : ℝ)*C₀/(time : ℝ)+C₁/(time : ℝ)^2)]
    change |χ x*q x-χ y*q y| ≤ _
    rw [show χ x*q x-χ y*q y = χ x*(q x-q y)+q y*(χ x-χ y) by ring]
    have hCutChange := hLip.dist_le_mul x y
    simp only [Real.dist_eq] at hCutChange
    calc
      _ ≤ |χ x*(q x-q y)|+|q y*(χ x-χ y)| := abs_add_le _ _
      _ ≤ (C₁/(time : ℝ)^2)*|x-y|+(C₀/(time : ℝ))*((K : ℝ)*|x-y|) := by
        rw [abs_mul, abs_mul]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hCut x)).trans (hChange x y))
          (mul_le_mul (hq y) hCutChange (abs_nonneg _) (by positivity))
      _ = _ := by ring

end LevyProbe
