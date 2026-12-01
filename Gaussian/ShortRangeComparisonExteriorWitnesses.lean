module

public import Gaussian.ShortRangeComparisonBlockGeometry
public import Gaussian.TruncatedCauchyGridProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interior witnesses for the actual exterior cutoff profile. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- Two rigid ranks inside the central force core suffice to separate
the initial smoothing sites from every exterior near edge. These
witnesses are chosen by rank, so no rigidity outside the core is used. -/
theorem exists_shortRangeComparison_exterior_witnesses
    {n coreRadius halfRadius cutoff sourceWidth nearRadius separation : ℕ}
    (center source : Fin n)
    (hLeft : coreRadius ≤ center.val) (hRight : center.val+coreRadius < n)
    (hHalf : halfRadius+cutoff ≤ coreRadius)
    (hSource : Nat.dist source.val center.val ≤ sourceWidth)
    (hSep : sourceWidth+nearRadius+separation ≤ halfRadius)
    (position : Fin n → ℝ) (origin : ℝ) {mesh δ gap : ℝ} (hMesh : 0 ≤ mesh)
    (hGap : δ+gap ≤ mesh*(separation:ℝ))
    (hRigid : ∀ i : Fin n, Nat.dist i.val center.val ≤ halfRadius →
      |position i-flatParticleGrid origin mesh i| ≤ δ) :
    let coreLeft := center.val-coreRadius
    let coreRight := center.val+coreRadius
    ∃ lo hi : Fin n,
      coreLeft+cutoff ≤ lo.val ∧ hi.val+cutoff ≤ coreRight ∧
      (∀ j ∈ shortRangeIndexBlock source nearRadius, position lo ≤ flatParticleGrid origin mesh j-gap) ∧
      (∀ j ∈ shortRangeIndexBlock source nearRadius, flatParticleGrid origin mesh j+gap ≤ position hi) := by
  intro coreLeft coreRight
  let lo : Fin n := ⟨center.val-halfRadius, (Nat.sub_le _ _).trans_lt center.isLt⟩
  let hi : Fin n := ⟨center.val+halfRadius, by omega⟩
  have hlo : Nat.dist lo.val center.val ≤ halfRadius := by
    change Nat.dist (center.val-halfRadius) center.val ≤ halfRadius
    unfold Nat.dist
    omega
  have hhi : Nat.dist hi.val center.val ≤ halfRadius := by
    change Nat.dist (center.val+halfRadius) center.val ≤ halfRadius
    unfold Nat.dist
    omega
  have hClose (j : Fin n) (hj : j ∈ shortRangeIndexBlock source nearRadius) :
      Nat.dist j.val center.val ≤ sourceWidth+nearRadius := by
    have hj' : Nat.dist j.val source.val ≤ nearRadius := by
      rw [Nat.dist_comm]
      exact (Finset.mem_filter.mp hj).2
    have h := Nat.dist.triangle_inequality j.val source.val center.val
    omega
  have hLower (j : Fin n) (hj : j ∈ shortRangeIndexBlock source nearRadius) :
      lo.val+separation ≤ j.val := by
    have h := hClose j hj
    change center.val-halfRadius+separation ≤ j.val
    unfold Nat.dist at h
    omega
  have hUpper (j : Fin n) (hj : j ∈ shortRangeIndexBlock source nearRadius) :
      j.val+separation ≤ hi.val := by
    have h := hClose j hj
    change j.val+separation ≤ center.val+halfRadius
    unfold Nat.dist at h
    omega
  refine ⟨lo,hi,?_,?_,?_,?_⟩
  · change center.val-coreRadius+cutoff ≤ center.val-halfRadius
    omega
  · change center.val+halfRadius+cutoff ≤ center.val+coreRadius
    omega
  · intro j hj
    have q : (lo.val:ℝ)+(separation:ℝ) ≤ (j.val:ℝ) := by exact_mod_cast hLower j hj
    have hDist := mul_le_mul_of_nonneg_left
      (show (separation:ℝ) ≤ (j.val:ℝ)-(lo.val:ℝ) by linarith only [q]) hMesh
    have hZ := (abs_le.mp (hRigid lo hlo)).2
    unfold flatParticleGrid at hZ ⊢
    nlinarith only [hDist,hZ,hGap]
  · intro j hj
    have q : (j.val:ℝ)+(separation:ℝ) ≤ (hi.val:ℝ) := by exact_mod_cast hUpper j hj
    have hDist := mul_le_mul_of_nonneg_left
      (show (separation:ℝ) ≤ (hi.val:ℝ)-(j.val:ℝ) by linarith only [q]) hMesh
    have hZ := (abs_le.mp (hRigid hi hhi)).1
    unfold flatParticleGrid at hZ ⊢
    nlinarith only [hDist,hZ,hGap]

end LevyProbe
