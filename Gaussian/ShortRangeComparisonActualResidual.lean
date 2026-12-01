module

public import Gaussian.ShortRangeComparisonReciprocalMask
public import Gaussian.ShortRangeComparisonCauchyObservables
public import Gaussian.ShortRangeWeightedComparison
public import Gaussian.ShortRangeComparisonSignedDrift
import Mathlib.Tactic.Positivity

/-! The actual cutoffs in the signed weighted generator and energy estimates. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the signed generator residual uses the
actual nested comparison masks. The small mask includes the exterior
cliques, whose degrees need not obey the central degree bound. -/
theorem abs_sum_mul_shortRangeComparisonActualResidual_le {n left right small large : ℕ}
    (hRadius : small ≤ large) (z v f g curvature continuum generatorError driftError extra : Fin n → ℝ)
    {scale tolerance : ℝ} (hScale : 0 ≤ scale) (hTol : 0 < tolerance)
    (hCurv : ∀ i, 0 ≤ curvature i)
    (hNear : ∀ i j, shortRangeIndexInverseGap left right small z i j ≠ 0 →
      |(g i-g j)*shortRangeIndexInverseGap left right small z i j| ≤ curvature i ∧
      |f j-f i+g i*(z i-z j)| ≤ curvature i*(z i-z j)^2)
    (hFarGenerator : ∀ i, |scale*shortRangeGenerator
      (fun j k => (shortRangeIndexAnnularInverseGap left right small large z j k)^2) f i-continuum i| ≤ generatorError i)
    (hFarDrift : ∀ i, |∑ j, shortRangeIndexAnnularInverseGap left right small large z i j| ≤ driftError i) :
    let rate := shortRangeIndexRate left right large scale z
    let drift (i : Fin n) := scale*(∑ j ∈ shortRangeIndexNeighbors left right large i, (z i-z j)⁻¹)+extra i
    let degree (i : Fin n) : ℝ := (shortRangeIndexNeighbors left right small i).card
    |∑ i, v i*(shortRangeGenerator rate f i-continuum i-g i*drift i)| ≤
      tolerance*shortRangeDirichletEnergy rate v+
        scale*((∑ i, degree i*(g i)^2)/(4*tolerance)+2*(∑ i, degree i*(|v i| *curvature i)))+
        ∑ i, |v i| *(generatorError i+ |g i| *(scale*driftError i+ |extra i|)) := by
  intro rate drift degree
  let near := shortRangeIndexInverseGap left right small z
  let far := shortRangeIndexAnnularInverseGap left right small large z
  have hEqRate : (fun i j => scale*((near i j)^2+(far i j)^2)) = rate :=
    (shortRangeIndexRate_eq_comparison_reciprocals hRadius scale z).symm
  have hEqDrift (i : Fin n) : scale*(∑ j, (near i j+far i j))+extra i = drift i := by
    simp_rw [show ∀ j, near i j+far i j = shortRangeIndexInverseGap left right large z i j from
      fun j => (shortRangeIndexInverseGap_eq_near_add_annular hRadius z i j).symm]
    rw [sum_shortRangeIndexInverseGap_eq_neighbors]
  have hCount (i : Fin n) : ((Finset.univ.filter (fun j => near i j ≠ 0)).card:ℝ) ≤ degree i := by
    change ((Finset.univ.filter (fun j => shortRangeIndexInverseGap left right small z i j ≠ 0)).card : ℝ) ≤
      ((shortRangeIndexNeighbors left right small i).card : ℝ)
    exact_mod_cast card_shortRangeIndexInverseGap_ne_zero_le left right small z i
  have h := abs_sum_mul_shortRangeResidual_le near far z v f g curvature degree continuum generatorError driftError extra
    hScale hTol (shortRangeIndexInverseGap_antisymm left right small z)
    (fun _ _ => shortRangeIndexInverseGap_mul_gap) hCount hCurv
    (fun i j hj => (hNear i j hj).1) (fun i j hj => (hNear i j hj).2) hFarGenerator hFarDrift
  simpa only [hEqRate,hEqDrift] using h

/-- The continuum time coefficient of the actual sampled comparison
profile is its paired generator at the physical large cutoff. -/
theorem shortRangeKernelCauchyComparisonPaths_timeDeriv_eq_generator
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) (left right large : ℕ) (scale amplitude : ℝ) (source : Fin n)
    (origin mesh : ℝ) {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hCutoffEq : (cutoff:ℝ) = (large:ℝ)*mesh) {s₀ s₁ t : ℝ} (h₀ : 0 < s₀) (ht : s₁ ≤ t) (ω : Ω) (i : Fin n) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    p.timeDeriv t ω i = truncatedCauchySymmetricGenerator density ((large:ℝ)*mesh)
      (p.profile.value t ω) (position t ω i) := by
  intro p
  let w (ψ : Ω) (j : Fin n) := mesh*shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ψ j
  have hAge : s₀ ≤ t-s₁+s₀ := le_add_of_nonneg_left (sub_nonneg.mpr ht)
  have h := truncatedCauchyComparisonProfile_timeDeriv_eq_generator Finset.univ (flatParticleGrid origin mesh)
    w hDensity hCutoff h₀ hAge ω (position t ω i)
  rw [← hCutoffEq]
  exact h

end LevyProbe
