module

public import Gaussian.CauchyGridMass
public import Gaussian.TruncatedCauchyGridNormalization
public import Gaussian.TruncatedCauchyScaling
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative normalization when the sampled integration variable lies on the particle grid. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: moving the sampling sites inside their
rigidity intervals changes the continuum column mass by the displacement
in units of the Cauchy scale. -/
theorem abs_mesh_mul_sum_truncatedCauchyDensity_rigid_sub_flat_le {n : ℕ} {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (x left : ℝ) {mesh rigidity : ℝ} (hMesh : 0 ≤ mesh) (hRigidity : 0 ≤ rigidity)
    (hSmall : rigidity ≤ Real.pi * (density : ℝ) * (time : ℝ)) (position : Fin n → ℝ)
    (hRigid : ∀ i, |position i - flatParticleGrid left mesh i| ≤ rigidity) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    let p := truncatedCauchyLebesgueDensity time density cutoff
    |mesh * (∑ i, p (position i - x)) - mesh * (∑ i : Fin n, p (flatParticleGrid left mesh i - x))| ≤
      (9 * Real.exp (u * (Real.pi + 1)) * (rigidity / (γ : ℝ))) * (1 + mesh / (γ : ℝ)) := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let p := truncatedCauchyLebesgueDensity time density cutoff
  let c := cauchyPDFReal 0 γ
  let D := 3 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)
  let G := flatParticleGrid (n := n) left mesh
  let F (y : ℝ) := p (y - x)
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (by positivity)
  have hγReal : (γ : ℝ) = Real.pi * (density : ℝ) * (time : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hp : Differentiable ℝ p := (contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff).differentiable
    (by simp)
  have hF (y : ℝ) : HasDerivAt F (deriv p (y - x)) y := by
    simpa only [F, Function.comp_def, id_eq, mul_one] using
      (hp (y - x)).hasDerivAt.comp y ((hasDerivAt_id y).sub_const x)
  have hDPoint (y : ℝ) : |deriv p (y - x)| ≤ D * c (y - x) := by
    have h := abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le hTime hDensity hCutoff 1 (y - x)
    simpa only [p, D, c, γ, u, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, pow_one, div_eq_mul_inv,
      one_mul, mul_assoc] using h
  have hPoint (i : Fin n) : |F (position i) - F (G i)| ≤ (3 * D * rigidity) * c (G i - x) := by
    have hc : 0 ≤ c (G i - x) := (cauchyPDF_pos 0 hγ.ne' _).le
    have hLocal (y : ℝ) (hy : y ∈ uIcc (G i) (position i)) :
        |deriv p (y - x)| ≤ 3 * D * c (G i - x) := by
      have hClose := (abs_sub_left_of_mem_uIcc hy).trans ((hRigid i).trans hSmall)
      have hProfile := cauchyPDFReal_le_three_mul_of_abs_sub_le hγ (y - x) (G i - x) (by
        rw [show y - x - (G i - x) = y - G i by ring, hγReal]
        exact hClose)
      exact (hDPoint y).trans ((mul_le_mul_of_nonneg_left hProfile hD).trans_eq (by ring))
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := fun y => deriv p (y - x))
      (C := 3 * D * c (G i - x)) (fun y _ => (hF y).hasDerivWithinAt)
      (fun y hy => by simpa only [Real.norm_eq_abs] using hLocal y hy) (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hRigid i) (by positivity)).trans_eq (by ring))
  change |mesh * (∑ i, F (position i)) - mesh * (∑ i, F (G i))| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hMesh, ← Finset.sum_sub_distrib]
  calc
    _ ≤ mesh * (∑ i, |F (position i) - F (G i)|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hMesh
    _ ≤ mesh * (∑ i, (3 * D * rigidity) * c (G i - x)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPoint i) hMesh
    _ = 3 * D * rigidity * (mesh * ∑ i, c (G i - x)) := by rw [← Finset.mul_sum]; ring
    _ ≤ 3 * D * rigidity * (1 + mesh / (γ : ℝ)) := mul_le_mul_of_nonneg_left
      (mesh_mul_sum_cauchyPDFReal_flat_le hγ x left hMesh) (by positivity)
    _ = _ := by dsimp [D, u, γ]; ring

/-- `universalityperturbation2`: the continuum smoothing column has mass
one up to the flat-grid mesh error, the rigidity error, and the
exponentially small endpoint spill (LSY v4 (3.171)). -/
theorem abs_mesh_mul_sum_truncatedCauchyDensity_rigid_sub_one_le {n : ℕ} {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (x left : ℝ) {mesh rigidity : ℝ} (hMesh : 0 ≤ mesh) (hRigidity : 0 ≤ rigidity)
    (hSmall : rigidity ≤ Real.pi * (density : ℝ) * (time : ℝ)) (position : Fin n → ℝ)
    (hRigid : ∀ i, |position i - flatParticleGrid left mesh i| ≤ rigidity)
    {R : ℝ} (hLeft : R < x - left) (hRight : R < left + (n : ℝ) * mesh - x) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    |mesh * (∑ i, truncatedCauchyLebesgueDensity time density cutoff (position i - x)) - 1| ≤
      (9 * Real.exp (u * (Real.pi + 1)) * (rigidity / (γ : ℝ))) * (1 + mesh / (γ : ℝ)) +
      (mesh * (3 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)) +
        2 * Real.exp ((2 * (time : ℝ) * (density : ℝ) - R) / (cutoff : ℝ))) := by
  let p := truncatedCauchyLebesgueDensity time density cutoff
  let m := mesh * (∑ i : Fin n, p (flatParticleGrid left mesh i - x))
  have hEven := even_truncatedCauchyLebesgueDensity hTime hDensity hCutoff
  have hFlat := abs_flatGrid_truncatedCauchyDensity_mass_error hTime hDensity hCutoff x left mesh hMesh n
  have hTail := integral_truncatedCauchyDensity_outside_le hTime hDensity hCutoff hLeft hRight
  have hChange : m = mesh * ∑ j ∈ Finset.range n, p (x - (left + (j : ℝ) * mesh)) := by
    simp only [m, flatParticleGrid]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => p ((left + (j : ℝ) * mesh) - x))]
    apply congrArg (mesh * ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [show left + (j : ℝ) * mesh - x = -(x - (left + (j : ℝ) * mesh)) by ring]
    exact hEven _
  have hFlatMass := hFlat.trans (add_le_add le_rfl hTail)
  change |mesh * (∑ i, p (position i - x)) - 1| ≤ _
  exact (abs_sub_le (mesh * ∑ i, p (position i - x)) m 1).trans (add_le_add
    (abs_mesh_mul_sum_truncatedCauchyDensity_rigid_sub_flat_le hTime hDensity hCutoff
      x left hMesh hRigidity hSmall position hRigid)
    (hChange.symm ▸ hFlatMass))

end LevyProbe
