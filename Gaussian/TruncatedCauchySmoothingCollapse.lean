module

public import Gaussian.CauchyFlatGridClippedMoment
public import Gaussian.TruncatedCauchyFiniteSmoothing
import Gaussian.TruncatedCauchyDerivativeTail
import Mathlib.Analysis.Calculus.MeanValue

/-! Comparing finite cutoff smoothing with a kernel based at one site. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the cutoff density's uniform height and
slope give the spatial difference estimate in LSY v4 (3.166). -/
theorem abs_sub_truncatedCauchyLebesgueDensity_le_min {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff) (x y : ℝ) :
    let γ := Real.pi*(density : ℝ)*(time : ℝ)
    let u := 2*(time : ℝ)*(density : ℝ)/(cutoff : ℝ)
    let B := 3*Real.exp (u*(Real.pi+1))*(Real.pi⁻¹*γ⁻¹)
    |truncatedCauchyLebesgueDensity time density cutoff x -
      truncatedCauchyLebesgueDensity time density cutoff y| ≤ 2*B*min (|x-y|/γ) 1 := by
  let γ := Real.pi*(density : ℝ)*(time : ℝ)
  let u := 2*(time : ℝ)*(density : ℝ)/(cutoff : ℝ)
  let B := 3*Real.exp (u*(Real.pi+1))*(Real.pi⁻¹*γ⁻¹)
  let p := truncatedCauchyLebesgueDensity time density cutoff
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hp : Differentiable ℝ p :=
    (contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff).differentiable (by simp)
  have hVal (z : ℝ) : |p z| ≤ B := by
    have h := abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_uniform hTime hDensity hCutoff 0 z
    dsimp only at h
    simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one] using h
  have hDeriv (z : ℝ) : |deriv p z| ≤ B/γ := by
    have h := abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le_uniform hTime hDensity hCutoff 1 z
    change |iteratedDeriv 1 p z| ≤ 3*Real.exp (u*(Real.pi+1))*
      (((1 : ℕ).factorial : ℝ)/γ^1)*(Real.pi⁻¹*γ⁻¹) at h
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, pow_one] at h
    exact h.trans_eq (by dsimp only [B]; ring)
  have hSlope : |p x-p y| ≤ (B/γ)*|x-y| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun z _ => hp z) (fun z _ => by simpa only [Real.norm_eq_abs] using hDeriv z)
      convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  change |p x-p y| ≤ 2*B*min (|x-y|/γ) 1
  by_cases h : |x-y|/γ ≤ 1
  · rw [min_eq_left h]
    calc
      _ ≤ (B/γ)*|x-y| := hSlope
      _ = B*(|x-y|/γ) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity)
  · rw [min_eq_right (lt_of_not_ge h).le, mul_one]
    exact ((abs_sub (p x) (p y)).trans (add_le_add (hVal x) (hVal y))).trans_eq (by ring)

private theorem min_div_le_mul_min_of_le {γ L a b : ℝ} (hγ : 0 < γ) (hL : 1 ≤ L)
    (hab : b ≤ γ → a ≤ L*b) : min (a/γ) 1 ≤ L*min (b/γ) 1 := by
  by_cases h : b/γ ≤ 1
  · rw [min_eq_left h, ← mul_div_assoc]
    exact (min_le_left _ _).trans
      (div_le_div_of_nonneg_right (hab ((div_le_one hγ).mp h)) hγ.le)
  · rw [min_eq_right (lt_of_not_ge h).le, mul_one]
    exact (min_le_right _ _).trans hL

/-- `universalityperturbation2`: a Cauchy-envelope initial vector can be
collapsed to its reference site at the logarithmic cost in LSY v4 (3.165).
The weights include the grid sampling factor, and the centers need only
obey the stated upper bound on their distances from the reference center. -/
theorem abs_truncatedCauchyFiniteSmoothing_sub_center_le {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {s h C L : ℝ} (hs : 0 < s) (hh : 0 < h) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hst : s ≤ Real.pi*(density : ℝ)*(time : ℝ))
    {ι : Type*} (sites : Finset ι) (labels : ι → ℤ) (hLabels : Set.InjOn labels (↑sites : Set ι))
    (a : ℤ) (centers weights : ι → ℝ) (center x : ℝ)
    (hMass : (∑ j ∈ sites, weights j) = 1)
    (hWeights : ∀ j ∈ sites, 0 ≤ weights j)
    (hProfile : ∀ j ∈ sites, weights j ≤ C*h*(s/(s^2+(h*((labels j : ℝ)-(a : ℝ)))^2)))
    (hCenters : ∀ j ∈ sites, |h*((labels j : ℝ)-(a : ℝ))| ≤ Real.pi*(density : ℝ)*(time : ℝ) →
      |centers j-center| ≤ L*|h*((labels j : ℝ)-(a : ℝ))|) :
    let γ := Real.pi*(density : ℝ)*(time : ℝ)
    let u := 2*(time : ℝ)*(density : ℝ)/(cutoff : ℝ)
    let B := 3*Real.exp (u*(Real.pi+1))*(Real.pi⁻¹*γ⁻¹)
    |truncatedCauchyFiniteSmoothing sites centers weights time density cutoff x -
      truncatedCauchyLebesgueDensity time density cutoff (x-center)| ≤
      16*B*C*L*(s/γ)*(2+Real.log (γ/s)) := by
  let γ := Real.pi*(density : ℝ)*(time : ℝ)
  let u := 2*(time : ℝ)*(density : ℝ)/(cutoff : ℝ)
  let B := 3*Real.exp (u*(Real.pi+1))*(Real.pi⁻¹*γ⁻¹)
  let p := truncatedCauchyLebesgueDensity time density cutoff
  let z (j : ι) := h*((labels j : ℝ)-(a : ℝ))
  have hγ : 0 < γ := hs.trans_le hst
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hEq : truncatedCauchyFiniteSmoothing sites centers weights time density cutoff x - p (x-center) =
      ∑ j ∈ sites, weights j*(p (x-centers j)-p (x-center)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMass, one_mul]
    rfl
  have hPoint (j : ι) (hj : j ∈ sites) : |weights j*(p (x-centers j)-p (x-center))| ≤
      (2*B*C*L*h)*cauchyClippedDistanceWeight s γ (z j) := by
    have hKernel := abs_sub_truncatedCauchyLebesgueDensity_le_min hTime hDensity hCutoff (x-centers j) (x-center)
    change |p (x-centers j)-p (x-center)| ≤ 2*B*min (|(x-centers j)-(x-center)|/γ) 1 at hKernel
    rw [show (x-centers j)-(x-center) = center-centers j by ring, abs_sub_comm center (centers j)] at hKernel
    have hMin : min (|centers j-center|/γ) 1 ≤ L*min (|z j|/γ) 1 :=
      min_div_le_mul_min_of_le hγ hL (hCenters j hj)
    have hDiff : |p (x-centers j)-p (x-center)| ≤ 2*B*(L*min (|z j|/γ) 1) :=
      hKernel.trans (mul_le_mul_of_nonneg_left hMin (by positivity))
    rw [abs_mul, abs_of_nonneg (hWeights j hj)]
    calc
      _ ≤ (C*h*(s/(s^2+(z j)^2)))*(2*B*(L*min (|z j|/γ) 1)) :=
        mul_le_mul (hProfile j hj) hDiff (abs_nonneg _) (by positivity)
      _ = _ := by unfold cauchyClippedDistanceWeight; ring
  change |truncatedCauchyFiniteSmoothing sites centers weights time density cutoff x-p (x-center)| ≤
    16*B*C*L*(s/γ)*(2+Real.log (γ/s))
  rw [hEq]
  have hMoment := mesh_mul_sum_cauchyClippedDistanceWeight_le hs hst hh (sites.image labels) a
  rw [Finset.sum_image hLabels] at hMoment
  calc
    _ ≤ ∑ j ∈ sites, |weights j*(p (x-centers j)-p (x-center))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ sites, (2*B*C*L*h)*cauchyClippedDistanceWeight s γ (z j) := Finset.sum_le_sum hPoint
    _ = (2*B*C*L)*(h*(∑ j ∈ sites, cauchyClippedDistanceWeight s γ (z j))) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ (2*B*C*L)*(8*(s/γ)*(2+Real.log (γ/s))) := mul_le_mul_of_nonneg_left
      hMoment (by positivity)
    _ = _ := by ring

end LevyProbe
