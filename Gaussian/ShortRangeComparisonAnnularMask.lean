module

public import Gaussian.ShortRangeComparisonReciprocalMask
public import Gaussian.ShortRangeBulkAnnularComparison
import Mathlib.Tactic.Ring

/-! The actual large-minus-small mask is the symmetric comparison annulus on a bulk row. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators

namespace LevyProbe

/-- For a central row the discarded reciprocal gaps come from the full
label annulus, with no contribution from the same-side exterior cliques. -/
theorem shortRangeIndexAnnularInverseGap_eq_bulk {n left right small large : ℕ} {i : Fin n}
    (hi : i.val ∈ Icc left right) (hRadius : small ≤ large) (z : Fin n → ℝ) (j : Fin n) :
    shortRangeIndexAnnularInverseGap left right small large z i j =
      shortRangeAnnularInvGap z small (large-small) i j := by
  have hLabel : small+(large-small) = large := by omega
  have hHull (r : ℕ) : shortRangeIndexAdjacent left right r i j ↔
      i ≠ j ∧ Nat.dist i.val j.val ≤ r := by
    rw [← mem_shortRangeIndexNeighbors]
    exact mem_shortRangeIndexNeighbors_of_bulk hi j
  have hMask : (shortRangeIndexAdjacent left right large i j ∧ ¬shortRangeIndexAdjacent left right small i j) ↔
      (small < Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ large) := by
    constructor
    · exact fun h => shortRangeIndexAdjacent_discarded_dist h.1 h.2
    · rintro ⟨hSmall,hLarge⟩
      have hne : i ≠ j := by
        intro h
        subst j
        simp only [Nat.dist_self, Nat.not_lt_zero] at hSmall
      exact ⟨(hHull large).mpr ⟨hne,hLarge⟩,
        fun h => hSmall.not_ge ((hHull small).mp h).2⟩
  simp only [shortRangeIndexAnnularInverseGap,shortRangeAnnularInvGap,hLabel,hMask]

/-- `universalityperturbation2`: in the actual masked generator the
bulk annular error and its reciprocal drift use the same normalized
physical mesh as the cutoff continuum PDE. -/
theorem shortRangeComparison_actual_annular_comparison {n left right small large : ℕ} {i : Fin n}
    (hi : i.val ∈ Icc left right) (hSmall : 0 < small) (hRadius : small ≤ large)
    (hLeft : large ≤ i.val) (hRight : i.val+large < n) (z : Fin n → ℝ) (origin : ℝ)
    {scale mesh density rigidity : ℝ} (hMesh : 0 < mesh) (hDensity : 0 ≤ density) (hRigidity : 0 ≤ rigidity)
    (hNormalize : scale = density*mesh) (hRes : 2*rigidity ≤ (small:ℝ)*mesh/2)
    (hRigid : ∀ j : Fin n, Nat.dist i.val j.val ≤ large → |z j-flatParticleGrid origin mesh j| ≤ rigidity)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M₁ M₂ : ℝ}
    (hD₁ : ∀ x, |deriv f x| ≤ M₁) (hD₂ : ∀ x, |iteratedDeriv 2 f x| ≤ M₂) :
    let a := (small:ℝ)*mesh
    let far := shortRangeIndexAnnularInverseGap left right small large z
    |scale*shortRangeGenerator (fun j k => (far j k)^2) (fun j => f (z j)) i-
      truncatedCauchySymmetricGenerator density ((large:ℝ)*mesh) f (z i)| ≤
      density*(2*((12*M₁*(2*rigidity)+3*M₁*mesh)/a)+2*M₂*a) ∧
    |scale*(∑ j, far i j)| ≤ density*(4*(2*rigidity)/a) := by
  intro a far
  have hSize : small+(large-small) = large := by omega
  have hLeft' : small+(large-small) ≤ i.val := by simpa only [hSize] using hLeft
  have hRight' : i.val+(small+(large-small)) < n := by simpa only [hSize] using hRight
  have hAnnulus := shortRange_bulk_annular_comparison z i small (large-small) hSmall
    hLeft' hRight' origin hMesh hDensity hRigidity hRes (fun j hj => hRigid j (by simpa only [hSize] using hj))
    hf hD₁ hD₂
  have hOuter : (small:ℝ)*mesh+((large-small:ℕ):ℝ)*mesh = (large:ℝ)*mesh := by
    rw [← add_mul,← Nat.cast_add,hSize]
  have hGen : shortRangeGenerator (fun j k => (far j k)^2) (fun j => f (z j)) i =
      shortRangeGenerator (fun j k => (shortRangeAnnularInvGap z small (large-small) j k)^2) (fun j => f (z j)) i := by
    unfold shortRangeGenerator
    exact Finset.sum_congr rfl fun j _ => by
      dsimp only
      rw [show far i j = _ from shortRangeIndexAnnularInverseGap_eq_bulk hi hRadius z j]
  have hDrift : (∑ j, far i j) = ∑ j, shortRangeAnnularInvGap z small (large-small) i j :=
    Finset.sum_congr rfl fun j _ => shortRangeIndexAnnularInverseGap_eq_bulk hi hRadius z j
  rw [hNormalize,hGen,hDrift]
  simpa only [hOuter,a] using hAnnulus

end LevyProbe
