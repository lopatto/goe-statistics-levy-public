module

public import Gaussian.CauchySpatialDerivatives
public import Gaussian.ShortRangeFlatGridQuadrature
public import Gaussian.TruncatedCauchyGridProfile
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The mass of the full Cauchy envelope on a flat or slightly perturbed grid. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the Cauchy profile varies by at most a
factor of three under a spatial displacement of one scale. -/
theorem cauchyPDFReal_le_three_mul_of_abs_sub_le {scale : ℝ≥0}
    (hScale : 0 < scale) (x y : ℝ) (hClose : |x - y| ≤ (scale : ℝ)) :
    cauchyPDFReal 0 scale x ≤ 3 * cauchyPDFReal 0 scale y := by
  let σ : ℝ := scale
  have hσ : 0 < σ := by exact_mod_cast hScale
  have hTri := abs_add_le x (y - x)
  rw [show x + (y - x) = y by ring, abs_sub_comm y x] at hTri
  have hY : |y| ≤ |x| + σ := hTri.trans (add_le_add le_rfl hClose)
  have hSq := (sq_le_sq₀ (abs_nonneg y) (by positivity : 0 ≤ |x| + σ)).mpr hY
  have hDenom : (y^2 + σ^2) / 3 ≤ x^2 + σ^2 := by
    nlinarith only [hSq, sq_nonneg (|x| - σ), sq_abs x, sq_abs y, sq_nonneg x]
  have hInv : (x^2 + σ^2)⁻¹ ≤ ((y^2 + σ^2) / 3)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hDenom
  simp only [cauchyPDFReal_def, sub_zero]
  change Real.pi⁻¹ * σ * (x^2 + σ^2)⁻¹ ≤ 3 * (Real.pi⁻¹ * σ * (y^2 + σ^2)⁻¹)
  calc
    _ ≤ Real.pi⁻¹ * σ * ((y^2 + σ^2) / 3)⁻¹ :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by rw [inv_div, div_eq_mul_inv]; ring

/-- `universalityperturbation2`: the full Cauchy profile has sampled
mass at most `1 + mesh / scale` on the flat grid. -/
theorem mesh_mul_sum_cauchyPDFReal_flat_le {n : ℕ} {scale : ℝ≥0} (hScale : 0 < scale)
    (x left : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) :
    mesh * (∑ i : Fin n, cauchyPDFReal 0 scale (flatParticleGrid left mesh i - x)) ≤
      1 + mesh / (scale : ℝ) := by
  let f (y : ℝ) := cauchyPDFReal 0 scale (y - x)
  let g (y : ℝ) := iteratedDeriv 1 (cauchyPDFReal 0 scale) (y - x)
  let b := left + (n : ℝ) * mesh
  have hb : left ≤ b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hMesh)
  have hg (y : ℝ) : HasDerivAt f (g y) y := by
    have hOuter := hasDerivAt_iteratedDeriv_cauchyPDFReal hScale 0 (y - x)
    have hInner := (hasDerivAt_id y).sub_const x
    simpa only [iteratedDeriv_zero, Nat.zero_add, f, g, Function.comp_def, id_eq, mul_one]
      using hOuter.comp y hInner
  have hgCont : Continuous g := by
    have h : Continuous (iteratedDeriv 1 (cauchyPDFReal 0 scale)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (hasDerivAt_iteratedDeriv_cauchyPDFReal hScale 1 y).continuousAt
    exact h.comp (continuous_id.sub continuous_const)
  have hfNonneg (y : ℝ) : 0 ≤ f y := (cauchyPDF_pos 0 hScale.ne' _).le
  have hfEq : f = cauchyPDFReal x scale := by
    funext y
    simp only [f, cauchyPDFReal_def, sub_zero]
  have hfInt : Integrable f := hfEq.symm ▸ integrable_cauchyPDFReal x
  have hfMass : (∫ y, f y) = 1 := by
    rw [hfEq, integral_cauchyPDFReal_eq_one x hScale.ne']
  have hBound (y : ℝ) : |g y| ≤ (scale : ℝ)⁻¹ * f y := by
    simpa only [g, f, Nat.factorial_one, Nat.cast_one, pow_one, one_div] using
      abs_iteratedDeriv_cauchyPDFReal_le hScale 1 (y - x)
  have hgInt : Integrable g := (hfInt.const_mul (scale : ℝ)⁻¹).mono'
    hgCont.aestronglyMeasurable (Eventually.of_forall fun y => (Real.norm_eq_abs (g y)).symm ▸ hBound y)
  have hgTotal : (∫ y, |g y|) ≤ (scale : ℝ)⁻¹ := by
    have h := integral_mono hgInt.abs (hfInt.const_mul (scale : ℝ)⁻¹) hBound
    rwa [integral_const_mul, hfMass, mul_one] at h
  have hfCell : (∫ y in left..b, f y) ≤ 1 := by
    rw [intervalIntegral.integral_of_le hb, ← hfMass]
    exact setIntegral_le_integral hfInt (Eventually.of_forall hfNonneg)
  have hgCell : (∫ y in left..b, |g y|) ≤ (scale : ℝ)⁻¹ := by
    rw [intervalIntegral.integral_of_le hb]
    exact (setIntegral_le_integral hgInt.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans hgTotal
  have hQuad := (abs_le.mp (abs_flatGrid_sum_sub_integral_le left mesh hMesh n hg hgCont)).2
  have hError := mul_le_mul_of_nonneg_left hgCell hMesh
  change mesh * (∑ i : Fin n, f (left + (i.val : ℝ) * mesh)) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f (left + (i : ℝ) * mesh)), div_eq_mul_inv]
  linarith only [hQuad, hfCell, hError]

/-- `universalityperturbation2`: if the positions lie within one Cauchy
scale of the reference grid, their sampled Cauchy mass is bounded uniformly. -/
theorem mesh_mul_sum_cauchyPDFReal_rigid_le {n : ℕ} {scale : ℝ≥0} (hScale : 0 < scale)
    (x left : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (position : Fin n → ℝ)
    (hRigid : ∀ i, |position i - flatParticleGrid left mesh i| ≤ (scale : ℝ)) :
    mesh * (∑ i : Fin n, cauchyPDFReal 0 scale (position i - x)) ≤
      3 * (1 + mesh / (scale : ℝ)) := by
  have hTerm (i : Fin n) : cauchyPDFReal 0 scale (position i - x) ≤
      3 * cauchyPDFReal 0 scale (flatParticleGrid left mesh i - x) := by
    apply cauchyPDFReal_le_three_mul_of_abs_sub_le hScale
    rw [show position i - x - (flatParticleGrid left mesh i - x) =
      position i - flatParticleGrid left mesh i by ring]
    exact hRigid i
  calc
    _ ≤ mesh * ∑ i : Fin n, 3 * cauchyPDFReal 0 scale (flatParticleGrid left mesh i - x) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hTerm i) hMesh
    _ = 3 * (mesh * ∑ i : Fin n, cauchyPDFReal 0 scale (flatParticleGrid left mesh i - x)) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mesh_mul_sum_cauchyPDFReal_flat_le hScale x left hMesh)
      (by norm_num)

end LevyProbe
