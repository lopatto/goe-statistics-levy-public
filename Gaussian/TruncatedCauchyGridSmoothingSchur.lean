module

public import Gaussian.TruncatedCauchyGridSmoothing
public import Gaussian.ShortRangeSmoothingSchur

/-! Initial sampled smoothing with the squared far-tail error used in homogenization. -/

@[expose] public section

noncomputable section

open scoped BigOperators NNReal Matrix

namespace LevyProbe

/-- `universalityperturbation2`: the initial sampled convolution has a
Dirichlet energy term and a norm error quadratic in both the row mass
defect and the inverse-square tail (LSY v4 Lemma 3.13). -/
theorem sampledTruncatedCauchyKernel_smoothing_error_squared_tail {n : ℕ}
    {time density cutoff : ℝ≥0} (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (left : ℝ) {mesh : ℝ} (hMesh : 0 < mesh) (position : Fin n → ℝ)
    (hShift : ∀ i, |position i - flatParticleGrid left mesh i| ≤
      Real.pi * (density : ℝ) * (time : ℝ))
    {radius : ℕ} (hRadius : 0 < radius) {error nearWeight : ℝ}
    (hError : 0 ≤ error) (hNearWeight : 0 ≤ nearWeight) (rate : Fin n → Fin n → ℝ)
    (hRate : ∀ i j, 0 ≤ rate i j)
    (hNear : ∀ i j, i ≠ j → Nat.dist i.val j.val ≤ radius →
      sampledTruncatedCauchyKernel time density cutoff left mesh position i j ≤ nearWeight * rate i j)
    (hRows : ∀ i, |(∑ j, sampledTruncatedCauchyKernel time density cutoff left mesh position i j) - 1| ≤ error)
    (v : Fin n → ℝ) :
    let P := sampledTruncatedCauchyKernel time density cutoff left mesh position
    let tailMass := (2 * (density : ℝ) * (time : ℝ) *
      Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)) / mesh) * (2 / (radius : ℝ))
    (∑ i, (v i - P.mulVec v i)^2) ≤
      4 * (1 + error) * nearWeight * shortRangeDirichletEnergy rate v +
        (4 * (error + tailMass)^2 + 2 * tailMass^2) * (∑ i, (v i)^2) := by
  let P := sampledTruncatedCauchyKernel time density cutoff left mesh position
  let tailMass := (2 * (density : ℝ) * (time : ℝ) *
    Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)) / mesh) * (2 / (radius : ℝ))
  let near : Matrix (Fin n) (Fin n) ℝ := fun i j => if radius < Nat.dist i.val j.val then 0 else P i j
  let far : Matrix (Fin n) (Fin n) ℝ := fun i j => if radius < Nat.dist i.val j.val then P i j else 0
  let dominant : Matrix (Fin n) (Fin n) ℝ := fun i j => nearWeight * rate i j + if i = j then P i j else 0
  have hP : ∀ i j, 0 ≤ P i j :=
    sampledTruncatedCauchyKernel_nonneg hTime hDensity hCutoff left hMesh.le position
  have hFarNonneg : ∀ i j, 0 ≤ far i j := fun i j => by
    unfold far
    split
    · exact hP i j
    · exact le_rfl
  have hNearNonneg : ∀ i j, 0 ≤ near i j := fun i j => by
    unfold near
    split
    · exact le_rfl
    · exact hP i j
  have hSplit : near + far = P := by
    ext i j
    rw [Matrix.add_apply]
    by_cases hij : radius < Nat.dist i.val j.val <;> simp [near, far, hij]
  have hDominant (i j : Fin n) : near i j ≤ dominant i j := by
    have hWeighted := mul_nonneg hNearWeight (hRate i j)
    by_cases hij : i = j
    · subst j
      simpa [near, dominant, Nat.dist_self] using le_add_of_nonneg_left (a := P i i) hWeighted
    by_cases hfar : radius < Nat.dist i.val j.val
    · simpa [near, dominant, hij, hfar] using hWeighted
    · simpa [near, dominant, hij, hfar] using hNear i j hij (le_of_not_gt hfar)
  have hRowError (i : Fin n) : |(∑ j, (near + far) i j) - 1| ≤ error := hSplit.symm ▸ hRows i
  have hMass (i : Fin n) : (∑ j, (near + far) i j) ≤ 1 + error := by
    have h := (abs_le.mp (hRowError i)).2
    linarith only [h]
  have hFarRow (i : Fin n) : (∑ j, far i j) ≤ tailMass := by
    have h := (sampledTruncatedCauchyKernel_tail_sum_le hTime hDensity hCutoff left hMesh
      position hShift i hRadius).1
    simpa only [Finset.sum_filter, far, P, tailMass] using h
  have hFarCol (i : Fin n) : (∑ j, far j i) ≤ tailMass := by
    have h := (sampledTruncatedCauchyKernel_tail_sum_le hTime hDensity hCutoff left hMesh
      position hShift i hRadius).2
    have hDist (j : Fin n) : Nat.dist j.val i.val = Nat.dist i.val j.val := Nat.dist_comm _ _
    simpa only [Finset.sum_filter, far, P, tailMass, hDist] using h
  have hEnergy : (∑ i, ∑ j, dominant i j * (v i - v j)^2) =
      nearWeight * shortRangeDirichletEnergy rate v := by
    simp only [shortRangeDirichletEnergy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp
    · simp only [dominant, ite_eq_right hij, add_zero]
      ring
  have ht : 0 ≤ tailMass := by dsimp [tailMass]; positivity
  have h := sum_sq_sub_mulVec_add_le_of_near_far near far dominant v hNearNonneg hFarNonneg hDominant
    hError (by positivity : 0 ≤ 1 + error) ht hRowError hMass hFarRow hFarCol
  rw [hSplit, hEnergy] at h
  change (∑ i, (v i - P.mulVec v i)^2) ≤
    4 * (1 + error) * nearWeight * shortRangeDirichletEnergy rate v +
      (4 * (error + tailMass)^2 + 2 * tailMass^2) * (∑ i, (v i)^2)
  nlinarith only [h]

end LevyProbe
