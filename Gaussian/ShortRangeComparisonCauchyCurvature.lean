module

public import Gaussian.ShortRangeComparisonCauchyProfile
public import Gaussian.TruncatedCauchyLocalizedDerivativeNorms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sampled Cauchy envelope controls the spatial Hessian along each near edge. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- The curvature majorant uses the Cauchy kernel at the old particle
position, where its counting mass is controlled by rigidity. -/
def shortRangeComparisonCauchyCurvature {n : ℕ} (time density cutoff : ℝ≥0)
    (origin mesh : ℝ) (w : Fin n → ℝ) (x : ℝ) : ℝ :=
  let γ := Real.toNNReal (Real.pi*(density:ℝ)*(time:ℝ))
  let u := 2*(time:ℝ)*(density:ℝ)/(cutoff:ℝ)
  (18*Real.exp (u*(Real.pi+1))/(γ:ℝ)^2) *
    (∑ j, (mesh*w j)*cauchyPDFReal 0 γ (x-flatParticleGrid origin mesh j))

/-- The Cauchy Hessian bound can be recentered anywhere within the
smoothing scale without replacing its summable spatial envelope. -/
theorem abs_iteratedDeriv_two_truncatedCauchyGridSmoothing_le_curvature {n : ℕ}
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (origin : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (w : Fin n → ℝ) (hW : ∀ j, 0 ≤ w j)
    {x y : ℝ} (hNear : |y-x| ≤ Real.pi*(density:ℝ)*(time:ℝ)) :
    |iteratedDeriv 2 (truncatedCauchyGridSmoothing time density cutoff origin mesh w) y| ≤
      shortRangeComparisonCauchyCurvature time density cutoff origin mesh w x := by
  let γ := Real.toNNReal (Real.pi*(density:ℝ)*(time:ℝ))
  let u := 2*(time:ℝ)*(density:ℝ)/(cutoff:ℝ)
  let C := 6*Real.exp (u*(Real.pi+1))/(γ:ℝ)^2
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (by positivity)
  let q (v : ℝ) (j : Fin n) := cauchyPDFReal 0 γ (v-flatParticleGrid origin mesh j)
  have hP (j : Fin n) : q y j ≤ 3*q x j := by
    apply cauchyPDFReal_le_three_mul_of_abs_sub_le hγ
    have hD : (y-flatParticleGrid origin mesh j)-(x-flatParticleGrid origin mesh j) = y-x := by ring
    rw [hD,Real.coe_toNNReal _ (by positivity)]
    exact hNear
  have h := abs_iteratedDeriv_truncatedCauchyFiniteSmoothing_le_cauchy Finset.univ
    (flatParticleGrid origin mesh) (fun j => mesh*w j) hTime hDensity hCutoff 2 y
  change |iteratedDeriv 2 (truncatedCauchyGridSmoothing time density cutoff origin mesh w) y| ≤ _
  refine h.trans ?_
  have hWn (j : Fin n) : 0 ≤ mesh*w j := mul_nonneg hMesh (hW j)
  simp only [abs_of_nonneg (hWn _)]
  norm_num [Nat.factorial]
  change 3*Real.exp (u*(Real.pi+1))*(2/(γ:ℝ)^2)*(∑ j, (mesh*w j)*q y j) ≤ _
  calc
    _ = C*(∑ j, (mesh*w j)*q y j) := by unfold C; simp only [div_eq_mul_inv]; ring
    _ ≤ C*(∑ j, (mesh*w j)*(3*q x j)) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hP j) (hWn j))
      unfold C
      positivity
    _ = _ := by
      unfold shortRangeComparisonCauchyCurvature C
      change _ = (18*Real.exp (u*(Real.pi+1))/(γ:ℝ)^2)*(∑ j, (mesh*w j)*q x j)
      have hThree : (∑ j, (mesh*w j)*(3*q x j)) = 3*(∑ j, (mesh*w j)*q x j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hThree]
      simp only [div_eq_mul_inv]
      ring

/-- The same curvature majorant has a normalized weighted `L¹` bound
on the rigid observation block, regardless of exterior site positions. -/
theorem mesh_mul_sum_shortRangeComparisonCauchyCurvature_le {n : ℕ}
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density)
    (core : Finset (Fin n)) (origin : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (w z : Fin n → ℝ)
    (hW : ∀ j, 0 ≤ w j)
    (hRigid : ∀ i ∈ core, |z i-flatParticleGrid origin mesh i| ≤ Real.pi*(density:ℝ)*(time:ℝ)) :
    let γ := Real.toNNReal (Real.pi*(density:ℝ)*(time:ℝ))
    let u := 2*(time:ℝ)*(density:ℝ)/(cutoff:ℝ)
    let C := 18*Real.exp (u*(Real.pi+1))/(γ:ℝ)^2
    mesh*(∑ i ∈ core, shortRangeComparisonCauchyCurvature time density cutoff origin mesh w (z i)) ≤
      (C*(3*(1+mesh/(γ:ℝ))))*(mesh*∑ j, w j) :=
  mesh_mul_sum_truncatedCauchyGridCurvature_on_le (cutoff := cutoff) hTime hDensity core origin hMesh w z hW hRigid

end LevyProbe
