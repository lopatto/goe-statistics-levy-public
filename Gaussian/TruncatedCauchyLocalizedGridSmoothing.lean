module

public import Gaussian.ShortRangeLocalizedSmoothing
public import Gaussian.TruncatedCauchyGridSmoothingSchur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial continuum smoothing on a bulk observation window. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators NNReal Matrix

namespace LevyProbe

/-- `universalityperturbation2`: the squared-tail bound for the sampled
smoothing needs rigidity and normalization only on the observed rows.
This is the localized initial estimate in LSY v4 (3.105)–(3.109). -/
theorem sampledTruncatedCauchyKernel_smoothing_error_on {n : ℕ}
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (core : Finset (Fin n)) (left : ℝ) {mesh : ℝ} (hMesh : 0 < mesh) (position : Fin n → ℝ)
    (hShift : ∀ i ∈ core, |position i - flatParticleGrid left mesh i| ≤
      Real.pi * (density : ℝ) * (time : ℝ))
    {radius : ℕ} (hRadius : 0 < radius) {error nearWeight : ℝ}
    (hError : 0 ≤ error) (hNearWeight : 0 ≤ nearWeight) (rate : Fin n → Fin n → ℝ)
    (hRate : ∀ i j, 0 ≤ rate i j)
    (hNear : ∀ i ∈ core, ∀ j, i ≠ j → Nat.dist i.val j.val ≤ radius →
      sampledTruncatedCauchyKernel time density cutoff left mesh position i j ≤ nearWeight * rate i j)
    (hRows : ∀ i ∈ core, |(∑ j, sampledTruncatedCauchyKernel time density cutoff left mesh position i j) - 1| ≤ error)
    (v : Fin n → ℝ) :
    let P := sampledTruncatedCauchyKernel time density cutoff left mesh position
    let tailMass := (2 * (density : ℝ) * (time : ℝ) *
      Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)) / mesh) * (2 / (radius : ℝ))
    (∑ i ∈ core, (v i - P.mulVec v i)^2) ≤
      4 * (1 + error) * nearWeight * shortRangeDirichletEnergy rate v +
        (4 * (error + tailMass)^2 + 2 * tailMass^2) * (∑ i, (v i)^2) := by
  let P := sampledTruncatedCauchyKernel time density cutoff left mesh position
  let position' (i : Fin n) := if i ∈ core then position i else flatParticleGrid left mesh i
  let P' := sampledTruncatedCauchyKernel time density cutoff left mesh position'
  let tailMass := (2 * (density : ℝ) * (time : ℝ) *
    Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)) / mesh) * (2 / (radius : ℝ))
  let near : Matrix (Fin n) (Fin n) ℝ := fun i j => if radius < Nat.dist i.val j.val then 0 else P' i j
  let far : Matrix (Fin n) (Fin n) ℝ := fun i j => if radius < Nat.dist i.val j.val then P' i j else 0
  let dominant : Matrix (Fin n) (Fin n) ℝ := fun i j => nearWeight * rate i j + if i = j then P' i j else 0
  have hShift' (i : Fin n) : |position' i - flatParticleGrid left mesh i| ≤
      Real.pi * (density : ℝ) * (time : ℝ) := by
    by_cases hi : i ∈ core
    · simpa [position', hi] using hShift i hi
    · simp [position', hi, show 0 ≤ Real.pi * (density : ℝ) * (time : ℝ) by positivity]
  have hSame (i : Fin n) (hi : i ∈ core) (j : Fin n) : P' i j = P i j := by
    simp only [P', P, sampledTruncatedCauchyKernel, position', ite_eq_left hi]
  have hP (i j : Fin n) : 0 ≤ P' i j :=
    sampledTruncatedCauchyKernel_nonneg hTime hDensity hCutoff left hMesh.le position' i j
  have hFarNonneg (i j : Fin n) : 0 ≤ far i j := by
    unfold far
    split
    · exact hP i j
    · exact le_rfl
  have hNearNonneg (i j : Fin n) : 0 ≤ near i j := by
    unfold near
    split
    · exact le_rfl
    · exact hP i j
  have hSplit : near + far = P' := by
    ext i j
    rw [Matrix.add_apply]
    by_cases hij : radius < Nat.dist i.val j.val <;> simp [near, far, hij]
  have hDominant (i : Fin n) (hi : i ∈ core) (j : Fin n) : near i j ≤ dominant i j := by
    have hWeighted := mul_nonneg hNearWeight (hRate i j)
    by_cases hij : i = j
    · subst j
      simpa [near, dominant, Nat.dist_self] using le_add_of_nonneg_left (a := P' i i) hWeighted
    by_cases hf : radius < Nat.dist i.val j.val
    · simpa [near, dominant, hij, hf] using hWeighted
    · simpa [near, dominant, hij, hf, hSame i hi j] using hNear i hi j hij (le_of_not_gt hf)
  have hRowError (i : Fin n) (hi : i ∈ core) : |(∑ j, (near + far) i j) - 1| ≤ error := by
    rw [hSplit]
    simp_rw [hSame i hi]
    exact hRows i hi
  have hFarRow (i : Fin n) : (∑ j, far i j) ≤ tailMass := by
    have h := (sampledTruncatedCauchyKernel_tail_sum_le hTime hDensity hCutoff left hMesh
      position' hShift' i hRadius).1
    simpa only [Finset.sum_filter, far, P', tailMass] using h
  have hFarCol (j : Fin n) : (∑ i ∈ core, far i j) ≤ tailMass := by
    have h := (sampledTruncatedCauchyKernel_tail_sum_le hTime hDensity hCutoff left hMesh
      position' hShift' j hRadius).2
    have hDist (i : Fin n) : Nat.dist i.val j.val = Nat.dist j.val i.val := Nat.dist_comm _ _
    have hFull : (∑ i, far i j) ≤ tailMass := by
      simpa only [Finset.sum_filter, far, P', tailMass, hDist] using h
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ core) (fun i _ _ => hFarNonneg i j)).trans hFull
  have hEnergyEq (i : Fin n) : (∑ j, dominant i j * (v i - v j)^2) =
      nearWeight * ∑ j, rate i j * (v j - v i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp
    · simp only [dominant, ite_eq_right hij, add_zero]
      ring
  have hEnergy : (∑ i ∈ core, ∑ j, dominant i j * (v i - v j)^2) ≤
      nearWeight * shortRangeDirichletEnergy rate v := by
    simp only [hEnergyEq, ← Finset.mul_sum, shortRangeDirichletEnergy]
    apply mul_le_mul_of_nonneg_left _ hNearWeight
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ core)
      (fun i _ _ => Finset.sum_nonneg fun j _ => mul_nonneg (hRate i j) (sq_nonneg _))
  have ht : 0 ≤ tailMass := by dsimp [tailMass]; positivity
  have h := sum_sq_sub_mulVec_add_le_of_near_far_on core near far dominant v
    (fun i _ => hNearNonneg i) (fun i _ => hFarNonneg i) hDominant hError ht hRowError (fun i _ => hFarRow i) hFarCol
  rw [hSplit] at h
  have hApply (i : Fin n) (hi : i ∈ core) : P'.mulVec v i = P.mulVec v i := by
    simp only [Matrix.mulVec, dotProduct, hSame i hi]
  have hLeft : (∑ i ∈ core, (v i - P'.mulVec v i)^2) = ∑ i ∈ core, (v i - P.mulVec v i)^2 :=
    Finset.sum_congr rfl fun i hi => by rw [hApply i hi]
  rw [hLeft] at h
  have hBound := add_le_add (mul_le_mul_of_nonneg_left hEnergy (by positivity : 0 ≤ 4 * (1 + error)))
    (le_refl ((4 * (error + tailMass)^2 + 2 * tailMass^2) * (∑ i, (v i)^2)))
  change (∑ i ∈ core, (v i - P.mulVec v i)^2) ≤
    4 * (1 + error) * nearWeight * shortRangeDirichletEnergy rate v +
      (4 * (error + tailMass)^2 + 2 * tailMass^2) * (∑ i, (v i)^2)
  nlinarith only [h, hBound]

end LevyProbe
