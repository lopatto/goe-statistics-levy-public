module

public import Gaussian.TruncatedCauchyGridProfile
public import Gaussian.ShortRangeWeightedSmoothing
public import Gaussian.ShortRangeNash

/-! The short-edge and long-edge error of the sampled continuum smoothing. -/

@[expose] public section

noncomputable section

open scoped BigOperators NNReal Matrix

namespace LevyProbe

/-- `universalityperturbation2`: if a sampled row has mass within the
stated error of one, its short-edge smoothing error is controlled by the
Dirichlet energy. The long-edge contribution uses the reciprocal-cutoff
tail of the sampled kernel (LSY v4 Lemma 3.13). -/
theorem sampledTruncatedCauchyKernel_smoothing_error {n : ℕ} {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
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
      2 * (1 + error) * nearWeight * shortRangeDirichletEnergy rate v +
        (2 * error^2 + 8 * (1 + error) * tailMass) * (∑ i, (v i)^2) := by
  let P := sampledTruncatedCauchyKernel time density cutoff left mesh position
  let tailMass := (2 * (density : ℝ) * (time : ℝ) *
    Real.exp (2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)) / mesh) * (2 / (radius : ℝ))
  let near : Matrix (Fin n) (Fin n) ℝ := fun i j => nearWeight * rate i j + if i = j then P i j else 0
  let far : Matrix (Fin n) (Fin n) ℝ := fun i j => if radius < Nat.dist i.val j.val then P i j else 0
  have hP : ∀ i j, 0 ≤ P i j :=
    sampledTruncatedCauchyKernel_nonneg hTime hDensity hCutoff left hMesh.le position
  have hFarNonneg : ∀ i j, 0 ≤ far i j := fun i j => by
    unfold far
    split
    · exact hP i j
    · exact le_rfl
  have hSplit (i j : Fin n) : P i j ≤ near i j + far i j := by
    have hWeighted := mul_nonneg hNearWeight (hRate i j)
    by_cases hij : i = j
    · subst j
      simp only [near, if_true]
      linarith only [hWeighted, hFarNonneg i i]
    by_cases hfar : radius < Nat.dist i.val j.val
    · simp only [near, far, ite_eq_right hij, ite_eq_left hfar, add_zero]
      linarith only [hWeighted]
    · simp only [near, far, ite_eq_right hij, ite_eq_right hfar, add_zero]
      exact hNear i j hij (le_of_not_gt hfar)
  have hMass : ∀ i, (∑ j, P i j) ≤ 1 + error := fun i => by
    have h := (abs_le.mp (hRows i)).2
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
  have hEnergy : (∑ i, ∑ j, near i j * (v i - v j)^2) =
      nearWeight * shortRangeDirichletEnergy rate v := by
    simp only [shortRangeDirichletEnergy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp
    · simp only [near, ite_eq_right hij, add_zero]
      ring
  have h := sum_sq_sub_mulVec_le_of_near_far P near far v hP hFarNonneg hSplit
    hError (by positivity : 0 ≤ 1 + error) hRows hMass hFarRow hFarCol
  rw [hEnergy] at h
  change (∑ i, (v i - P.mulVec v i)^2) ≤
    2 * (1 + error) * nearWeight * shortRangeDirichletEnergy rate v +
      (2 * error^2 + 8 * (1 + error) * tailMass) * (∑ i, (v i)^2)
  nlinarith only [h]

end LevyProbe
