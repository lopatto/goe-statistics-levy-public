module

public import Gaussian.ShortRangeComparisonPaths
public import Gaussian.ShortRangeItoEnergyDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The absolute comparison-drift remainder in the normalized energy identity. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: LSY v4 (3.114) controls the absolute
value of the drift left after removing the normalized Dirichlet energy. -/
theorem abs_shortRangeComparisonEnergyDrift_add_energy_le {Ω ι : Type*} [Fintype ι]
    (p : ShortRangeComparisonPaths Ω ι) (rate : ι → ι → ℝ) (hSym : ∀ i j, rate i j = rate j i)
    (t : ℝ) (ω : Ω) {scale σ tolerance residualError hessMass gradMass : ℝ} (hScale : 0 ≤ scale)
    (hRate : ∀ i, p.amplitudeDrift t ω i = shortRangeGenerator rate (p.weight t ω) i)
    (hResidual : |scale*(∑ i, p.diff t ω i*(shortRangeGenerator rate (p.value t ω) i-
      p.timeDeriv t ω i-p.grad t ω i*p.particleDrift t ω i))| ≤
        tolerance*(scale*shortRangeDirichletEnergy rate (p.diff t ω))+residualError)
    (hHess : scale*(∑ i, |p.diff t ω i| * |p.hess t ω i|) ≤ hessMass)
    (hGrad : scale*(∑ i, (p.grad t ω i)^2) ≤ gradMass) :
    |p.drift scale σ t ω+scale*shortRangeDirichletEnergy rate (p.diff t ω)| ≤
      (2*tolerance)*(scale*shortRangeDirichletEnergy rate (p.diff t ω))+2*residualError+σ^2*(hessMass+gradMass) := by
  let R := scale*(∑ i, p.diff t ω i*(shortRangeGenerator rate (p.value t ω) i-
    p.timeDeriv t ω i-p.grad t ω i*p.particleDrift t ω i))
  let H := scale*(∑ i, p.diff t ω i*p.hess t ω i)
  let G := scale*(∑ i, (p.grad t ω i)^2)
  have hDiff : p.diff t ω = p.weight t ω-p.value t ω := rfl
  have hD : p.drift scale σ t ω+scale*shortRangeDirichletEnergy rate (p.diff t ω) = 2*R-σ^2*H+σ^2*G := by
    unfold ShortRangeComparisonPaths.drift shortRangeComparisonEnergyCellDrift
    simp_rw [hRate,hDiff]
    rw [sum_shortRangeItoEnergyDrift_eq rate hSym]
    dsimp only [R,H,G]
    rw [hDiff]
    ring
  have hH : |H| ≤ hessMass := by
    unfold H
    rw [abs_mul,abs_of_nonneg hScale]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hScale).trans ?_
    simpa only [abs_mul] using hHess
  have hG : 0 ≤ G := mul_nonneg hScale (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hAbs : |2*R-σ^2*H+σ^2*G| ≤ 2*|R|+σ^2*|H|+σ^2*G := by
    refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq ?_
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),abs_of_nonneg (sq_nonneg σ),abs_of_nonneg hG]
  rw [hD]
  refine hAbs.trans ?_
  have hR := mul_le_mul_of_nonneg_left hResidual (by norm_num : (0:ℝ) ≤ 2)
  have hH' := mul_le_mul_of_nonneg_left hH (sq_nonneg σ)
  have hG' := mul_le_mul_of_nonneg_left hGrad (sq_nonneg σ)
  change 2*|R| ≤ _ at hR
  change σ^2*G ≤ _ at hG'
  nlinarith only [hR,hH',hG']

end LevyProbe
