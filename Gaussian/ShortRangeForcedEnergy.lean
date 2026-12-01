module

public import Gaussian.ShortRangeNash
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Energy estimates for forcing by a divergence of antisymmetric short-range fluxes. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: an antisymmetric forcing flux is paired
with the difference of the two endpoint values. -/
theorem sum_mul_flux_eq (f : ι → ℝ) (flux : ι → ι → ℝ)
    (hFlux : ∀ i j, flux j i = -flux i j) :
    (∑ i, f i * ∑ j, flux i j) =
      (1 / 2) * ∑ i, ∑ j, (f i - f j) * flux i j := by
  have hSwap : (∑ i, ∑ j, f j * flux i j) = -(∑ i, ∑ j, f i * flux i j) := by
    calc
      _ = ∑ i, ∑ j, f i * flux j i := Finset.sum_comm
      _ = ∑ i, ∑ j, -(f i * flux i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hFlux i j, mul_neg]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  simp only [Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, hSwap]
  ring

private theorem abs_mul_le_weighted_squares {rate tolerance flux delta : ℝ}
    (hRate : 0 ≤ rate) (hTolerance : 0 < tolerance) (hSupport : rate = 0 → flux = 0) :
    |delta * flux| ≤ tolerance * (rate * delta^2) + flux^2 / (4 * tolerance * rate) := by
  rcases hRate.eq_or_lt with hZero | hPos
  · rw [← hZero, hSupport hZero.symm]
    simp
  have hScale : 0 < 4 * tolerance * rate := by positivity
  rw [abs_mul, ← sq_abs delta, ← sq_abs flux]
  apply le_of_mul_le_mul_right _ hScale
  rw [add_mul, div_mul_cancel₀ _ hScale.ne']
  nlinarith only [sq_nonneg (2 * tolerance * rate * |delta| - |flux|)]

/-- `universalityperturbation2`: the divergence pairing is absorbed into
a chosen fraction of the Dirichlet energy plus the weighted squared flux.
This is the energy absorption used for close edges in LSY v4 (3.133)–(3.137). -/
theorem abs_sum_mul_flux_le (rate flux : ι → ι → ℝ) (f : ι → ℝ)
    (hRate : ∀ i j, 0 ≤ rate i j) (hFlux : ∀ i j, flux j i = -flux i j)
    (hSupported : ∀ i j, rate i j = 0 → flux i j = 0) {tolerance : ℝ}
    (hTolerance : 0 < tolerance) :
    |∑ i, f i * ∑ j, flux i j| ≤
      (tolerance / 2) * shortRangeDirichletEnergy rate f +
        (1 / 2) * ∑ i, ∑ j, (flux i j)^2 / (4 * tolerance * rate i j) := by
  rw [sum_mul_flux_eq f flux hFlux, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hTriangle :
      |∑ i, ∑ j, (f i - f j) * flux i j| ≤ ∑ i, ∑ j, |(f i - f j) * flux i j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have hYoung :
      (∑ i, ∑ j, |(f i - f j) * flux i j|) ≤
        ∑ i, ∑ j, (tolerance * (rate i j * (f j - f i)^2) +
          (flux i j)^2 / (4 * tolerance * rate i j)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := abs_mul_le_weighted_squares (delta := f i - f j)
      (hRate i j) hTolerance (hSupported i j)
    rwa [show (f i - f j)^2 = (f j - f i)^2 by ring] at h
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, (tolerance * (rate i j * (f j - f i)^2) +
          (flux i j)^2 / (4 * tolerance * rate i j)) :=
      mul_le_mul_of_nonneg_left (hTriangle.trans hYoung) (by norm_num)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, shortRangeDirichletEnergy]
      ring

/-- `universalityperturbation2`: exact derivative of the squared norm
with a general forcing vector. -/
theorem hasDerivWithinAt_shortRange_energy_forced {rate : ι → ι → ℝ} {f : ℝ → ι → ℝ}
    {force : ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hDeriv : HasDerivWithinAt f (shortRangeGenerator rate (f t) + force) s t)
    (hSym : ∀ i j, rate i j = rate j i) :
    HasDerivWithinAt (fun u => ∑ i, (f u i)^2)
      (-shortRangeDirichletEnergy rate (f t) + 2 * ∑ i, f t i * force i) s t := by
  have hCoord := hasDerivWithinAt_pi.mp hDeriv
  have hTerm (i : ι) : HasDerivWithinAt (fun u => (f u i)^2)
      (2 * (f t i * (shortRangeGenerator rate (f t) i + force i))) s t := by
    convert (hCoord i).pow 2 using 1
    simp only [Pi.add_apply]
    ring
  have hSum : HasDerivWithinAt (fun u => ∑ i, (f u i)^2)
      (∑ i, 2 * (f t i * (shortRangeGenerator rate (f t) i + force i))) s t :=
    HasDerivWithinAt.fun_sum (fun i _ => hTerm i)
  convert hSum using 1
  rw [← Finset.mul_sum]
  simp_rw [mul_add, Finset.sum_add_distrib, sum_mul_shortRangeGenerator_eq rate hSym]
  unfold shortRangeDirichletEnergy
  ring

end LevyProbe
