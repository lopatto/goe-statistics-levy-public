module

public import Gaussian.ShortRangeCutoffAdjacency
public import Gaussian.FlatParticleRigidity
public import Gaussian.ShortRangeIndexSobolev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cutoff diffusion rates on a continuous ordered particle trajectory. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

variable {n : ℕ}

private theorem continuousOn_scaled_invSqGap {D : Set ℝ} (z : ℝ → Fin n → ℝ)
    (hZ : ∀ i, ContinuousOn (fun t => z t i) D) (hMono : ∀ t ∈ D, StrictMono (z t))
    {i j : Fin n} (hij : i ≠ j) (scale : ℝ) :
    ContinuousOn (fun t => scale * ((z t i - z t j)^2)⁻¹) D :=
  continuousOn_const.mul (((hZ i).sub (hZ j)).pow 2 |>.inv₀ fun t ht =>
    pow_ne_zero 2 (sub_ne_zero.mpr ((hMono t ht).injective.ne hij)))

/-- `universalityperturbation2`: on strictly ordered continuous particle
paths, the LSY cutoff defines continuous finite evolution rates. -/
theorem continuousOn_shortRangeIndexRate {D : Set ℝ} (z : ℝ → Fin n → ℝ)
    (hZ : ∀ i, ContinuousOn (fun t => z t i) D) (hMono : ∀ t ∈ D, StrictMono (z t))
    (left right radius : ℕ) (scale : ℝ) (i j : Fin n) :
    ContinuousOn (fun t => shortRangeIndexRate left right radius scale (z t) i j) D := by
  by_cases h : shortRangeIndexAdjacent left right radius i j
  · simpa only [shortRangeIndexRate, ite_eq_left h] using continuousOn_scaled_invSqGap z hZ hMono h.1 scale
  · simpa only [shortRangeIndexRate, ite_eq_right h] using (continuousOn_const : ContinuousOn (fun _ => (0:ℝ)) D)

/-- The discarded interaction between two cutoff sizes is continuous on
the same strictly ordered path. -/
theorem continuousOn_shortRangeIndexDiscardedRate {D : Set ℝ} (z : ℝ → Fin n → ℝ)
    (hZ : ∀ i, ContinuousOn (fun t => z t i) D) (hMono : ∀ t ∈ D, StrictMono (z t))
    (left right small large : ℕ) (scale : ℝ) (i j : Fin n) :
    ContinuousOn (fun t => shortRangeIndexDiscardedRate left right small large scale (z t) i j) D := by
  by_cases h : shortRangeIndexAdjacent left right large i j ∧ ¬shortRangeIndexAdjacent left right small i j
  · simpa only [shortRangeIndexDiscardedRate, ite_eq_left h] using continuousOn_scaled_invSqGap z hZ hMono h.1.1 scale
  · simpa only [shortRangeIndexDiscardedRate, ite_eq_right h] using
      (continuousOn_const : ContinuousOn (fun _ => (0:ℝ)) D)

/-- `universalityperturbation2`: rigidity of just the two endpoints of
a retained edge gives the rate lower bound in the bulk energy estimate. -/
theorem shortRangeIndexRate_lower_of_endpoint_rigidity {left right radius : ℕ} {scale mesh δ x₀ : ℝ}
    {z : Fin n → ℝ} {i j : Fin n} (hAdj : shortRangeIndexAdjacent left right radius i j)
    (hScale : 0 ≤ scale) (hMesh : 0 < mesh) (hδ : 0 ≤ δ) (hMono : StrictMono z)
    (hi : |z i - flatParticleGrid x₀ mesh i| ≤ δ) (hj : |z j - flatParticleGrid x₀ mesh j| ≤ δ) :
    (scale / (mesh + 2*δ)^2) * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ ≤
      shortRangeIndexRate left right radius scale z i j := by
  let d : ℝ := Nat.dist i.val j.val
  have hd : 1 ≤ d := by
    dsimp only [d]
    exact_mod_cast Nat.succ_le_of_lt (Nat.dist_pos_of_ne (fun h => hAdj.1 (Fin.ext h)))
  have hd₀ : 0 < d := by linarith only [hd]
  have hGap := abs_abs_gap_sub_flat_le x₀ mesh hMesh.le z i j
  have hAbs := (abs_le.mp (hGap.trans (add_le_add hi hj))).2
  change |z i-z j| - mesh*d ≤ δ+δ at hAbs
  have hD := mul_le_mul_of_nonneg_left hd hδ
  have hMax : |z i-z j| ≤ (mesh+2*δ)*d := by linarith only [hAbs, hD]
  have hSquare := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hMax
  rw [sq_abs] at hSquare
  have hDen : 0 < (z i-z j)^2 := sq_pos_iff.mpr (sub_ne_zero.mpr (hMono.injective.ne hAdj.1))
  have hInv := (inv_le_inv₀ (by positivity : 0 < ((mesh+2*δ)*d)^2) hDen).mpr hSquare
  rw [shortRangeIndexRate, ite_eq_left hAdj]
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hInv hScale)
  change (scale/(mesh+2*δ)^2)*(d^2)⁻¹ = scale*(((mesh+2*δ)*d)^2)⁻¹
  simp only [div_eq_mul_inv, mul_pow, mul_inv]
  ring

/-- `universalityperturbation2`: the same rigidity assumptions give an
upper rate bound whenever the flat gap exceeds four endpoint errors. -/
theorem shortRangeIndexRate_upper_of_endpoint_rigidity {left right radius : ℕ} {scale mesh δ x₀ : ℝ}
    {z : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) (hScale : 0 ≤ scale) (hMesh : 0 < mesh)
    (hi : |z i - flatParticleGrid x₀ mesh i| ≤ δ) (hj : |z j - flatParticleGrid x₀ mesh j| ≤ δ)
    (hFar : 4*δ ≤ mesh * (Nat.dist i.val j.val : ℝ)) :
    shortRangeIndexRate left right radius scale z i j ≤ (4*scale / mesh^2)*((Nat.dist i.val j.val : ℝ)^2)⁻¹ := by
  let d : ℝ := Nat.dist i.val j.val
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Nat.dist_pos_of_ne (fun h => hij (Fin.ext h))
  have hGap := abs_abs_gap_sub_flat_le x₀ mesh hMesh.le z i j
  have hAbs := (abs_le.mp (hGap.trans (add_le_add hi hj))).1
  change -(δ+δ) ≤ |z i-z j| - mesh*d at hAbs
  change 4*δ ≤ mesh*d at hFar
  have hMin : mesh*d/2 ≤ |z i-z j| := by linarith only [hAbs, hFar]
  have hPos : 0 < mesh*d/2 := by positivity
  have hSquare := (sq_le_sq₀ hPos.le (abs_nonneg _)).mpr hMin
  rw [sq_abs] at hSquare
  have hDen : 0 < (z i-z j)^2 := by
    rw [← sq_abs]
    exact sq_pos_of_pos (hPos.trans_le hMin)
  have hInv := (inv_le_inv₀ hDen (sq_pos_of_pos hPos)).mpr hSquare
  change shortRangeIndexRate left right radius scale z i j ≤ (4*scale/mesh^2)*(d^2)⁻¹
  unfold shortRangeIndexRate
  split
  · refine (mul_le_mul_of_nonneg_left hInv hScale).trans_eq ?_
    simp only [div_eq_mul_inv, mul_pow, mul_inv]
    norm_num
    ring
  · positivity

/-- `universalityperturbation2`: every distinct pair in the observation
block is retained when its diameter is at most the index cutoff. Thus
one can apply the local Sobolev estimate with endpoint rigidity only. -/
theorem shortRangeIndexRate_lower_on_block {left right cutoff radius : ℕ} {scale mesh δ x₀ : ℝ}
    {z : Fin n → ℝ} (center : Fin n) (hWidth : 2 * radius ≤ cutoff)
    (hScale : 0 ≤ scale) (hMesh : 0 < mesh) (hδ : 0 ≤ δ) (hMono : StrictMono z)
    (hRigid : ∀ i ∈ shortRangeIndexBlock center radius, |z i - flatParticleGrid x₀ mesh i| ≤ δ)
    (i : Fin n) (hi : i ∈ shortRangeIndexBlock center radius)
    (j : Fin n) (hj : j ∈ shortRangeIndexBlock center radius) (hij : i ≠ j) :
    (scale / (mesh + 2*δ)^2) * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ ≤
      shortRangeIndexRate left right cutoff scale z i j := by
  have hdi : Nat.dist center.val i.val ≤ radius := (Finset.mem_filter.mp hi).2
  have hdj : Nat.dist center.val j.val ≤ radius := (Finset.mem_filter.mp hj).2
  have hdist := Nat.dist.triangle_inequality i.val center.val j.val
  rw [Nat.dist_comm i.val center.val] at hdist
  have hAdj : shortRangeIndexAdjacent left right cutoff i j :=
    ⟨hij, Or.inl (hdist.trans (by omega))⟩
  exact shortRangeIndexRate_lower_of_endpoint_rigidity hAdj hScale hMesh hδ hMono (hRigid i hi) (hRigid j hj)

end LevyProbe
