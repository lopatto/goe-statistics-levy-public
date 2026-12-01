module

public import Gaussian.ShortRangeEnergy
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Weighted energy identities for the short-range finite-speed estimate in LSY v4, §4.1. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: conjugating the symmetric generator by a weight gives
a dissipative term and an exact quadratic weight-difference term. -/
theorem shortRange_weightedDissipation_eq (rate : ι → ι → ℝ)
    (hSym : ∀ i j, rate i j = rate j i) (w f : ι → ℝ) :
    (∑ i, 2 * (w i)^2 * f i * shortRangeGenerator rate f i) =
      -(∑ i, ∑ j, rate i j * (w j * f j - w i * f i)^2) +
        ∑ i, ∑ j, rate i j * (w j - w i)^2 * f i * f j := by
  have hterm (i j : ι) :
      rate i j * (w j ^ 2 * f j - w i ^ 2 * f i) * (f j - f i) =
        rate i j * (w j*f j - w i*f i)^2 - rate i j * (w j-w i)^2 * f i * f j := by ring
  calc
    _ = 2 * ∑ i, (w i^2 * f i) * shortRangeGenerator rate f i := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_mul_shortRangeGenerator_eq rate hSym (fun i => w i^2 * f i) f]
      simp only [hterm, Finset.sum_sub_distrib]
      ring

/-- `universalityperturbation2`: the full derivative of the deterministic weighted energy,
with the finite-speed weight allowed to evolve in time. -/
theorem ShortRangeSolutionOn.hasDerivWithinAt_weightedEnergy {rate : ℝ → ι → ι → ℝ}
    {f w : ℝ → ι → ℝ} {s : Set ℝ} (hf : ShortRangeSolutionOn rate f s)
    {t : ℝ} (ht : t ∈ s) (hSym : ∀ i j, rate t i j = rate t j i) (w' : ι → ℝ)
    (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun u => ∑ i, (w u i * f u i)^2)
      ((∑ i, 2 * w' i * w t i * (f t i)^2) -
        (∑ i, ∑ j, rate t i j * (w t j * f t j - w t i * f t i)^2) +
        ∑ i, ∑ j, rate t i j * (w t j - w t i)^2 * f t i * f t j) s t := by
  have hTerm (i : ι) : HasDerivWithinAt (fun u => (w u i * f u i)^2)
      (2 * w' i * w t i * (f t i)^2 +
        2 * (w t i)^2 * f t i * shortRangeGenerator (rate t) (f t) i) s t := by
    convert ((hasDerivWithinAt_pi.mp hw i).mul (hasDerivWithinAt_pi.mp (hf t ht) i)).pow 2 using 1
    simp only [Pi.mul_apply]
    ring
  have hSum : HasDerivWithinAt (fun u => ∑ i, (w u i * f u i)^2)
      (∑ i, (2 * w' i * w t i * (f t i)^2 +
        2 * (w t i)^2 * f t i * shortRangeGenerator (rate t) (f t) i)) s t :=
    HasDerivWithinAt.fun_sum (fun i _ => hTerm i)
  rw [Finset.sum_add_distrib, shortRange_weightedDissipation_eq (rate t) hSym] at hSum
  convert hSum using 1
  ring

private theorem abs_sum_mul_le_of_symmetric_rowSum (c : ι → ι → ℝ) (v : ι → ℝ) (A : ℝ)
    (hSym : ∀ i j, c i j = c j i) (hc : ∀ i j, 0 ≤ c i j)
    (hRow : ∀ i, (∑ j, c i j) ≤ A) :
    |∑ i, ∑ j, c i j * v i * v j| ≤ A * ∑ i, (v i)^2 := by
  let q (i j : ι) := c i j * (v i)^2
  have hswap : (∑ i, ∑ j, q j i) = ∑ i, ∑ j, q i j := Finset.sum_comm
  have hprod (i j : ι) : |c i j * v i * v j| ≤ (q i j + q j i) / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hc i j)]
    have hv : |v i| * |v j| ≤ ((v i)^2 + (v j)^2) / 2 := by
      nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    have h := mul_le_mul_of_nonneg_left hv (hc i j)
    simpa only [q, ← hSym i j] using show
      c i j * |v i| * |v j| ≤ (c i j * (v i)^2 + c i j * (v j)^2) / 2 by linarith [h]
  calc
    _ ≤ ∑ i, ∑ j, |c i j * v i * v j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (q i j + q j i) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hprod i j
    _ = ∑ i, ∑ j, q i j := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hswap]
      ring
    _ ≤ _ := by
      simp only [q, ← Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hRow i) (sq_nonneg _)

/-- `universalityperturbation2`: the quadratic error from a positive weight is bounded
by the maximum row sum of the relative squared weight differences. This is the
deterministic row-sum step in the finite-speed argument. -/
theorem abs_shortRangeWeightError_le (rate : ι → ι → ℝ) (w f : ι → ℝ) (A : ℝ)
    (hSym : ∀ i j, rate i j = rate j i) (hr : ∀ i j, 0 ≤ rate i j)
    (hw : ∀ i, 0 < w i)
    (hRow : ∀ i, (∑ j, rate i j * (w j - w i)^2 / (w i * w j)) ≤ A) :
    |∑ i, ∑ j, rate i j * (w j - w i)^2 * f i * f j| ≤ A * ∑ i, (w i * f i)^2 := by
  let c (i j : ι) := rate i j * (w j - w i)^2 / (w i * w j)
  let v (i : ι) := w i * f i
  have hC (i j : ι) : c i j = c j i := by
    unfold c
    rw [hSym i j, mul_comm (w i) (w j)]
    congr 2
    ring
  have hNonneg (i j : ι) : 0 ≤ c i j :=
    div_nonneg (mul_nonneg (hr i j) (sq_nonneg _)) (mul_nonneg (hw i).le (hw j).le)
  have hc (i j : ι) : c i j * v i * v j = rate i j * (w j - w i)^2 * f i * f j := by
    unfold c v
    field_simp [(hw i).ne', (hw j).ne']
  simpa only [hc, v] using abs_sum_mul_le_of_symmetric_rowSum c v A hC hNonneg hRow

end LevyProbe
