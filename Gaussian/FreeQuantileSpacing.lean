module

public import Gaussian.FreeSpectralCDF
public import Gaussian.QuantileSpacing
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Spatial classical-location expansion on the original homogenization scales. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- `universalityperturbation2`: the spatial increment of the finite free
classical locations is the increment of their ranks divided by the density
at the first location, with a quadratic error in the rank increment. -/
theorem abs_free_spacing_sub_rank_div_density_le {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s u v c L p q : ℝ} (hs : 0 < s) (hc : 0 < c) (hL : 0 ≤ L)
    (hFloor : ∀ z ∈ uIcc u v, c ≤ freeDensity x s z)
    (hLip : ∀ z ∈ uIcc u v, |freeDensity x s z-freeDensity x s u| ≤ L*|z-u|)
    (hu : (∫ z in Iic u, freeDensity x s z) = p) (hv : (∫ z in Iic v, freeDensity x s z) = q) :
    |v-u-(q-p)/freeDensity x s u| ≤ (L/c^3)*(q-p)^2 := by
  have hCont := (finiteEmpirical_subordinationBoundary n x s hn hs).2.1
  refine abs_spacing_sub_mass_div_density_le hCont hc hL hFloor hLip ?_
  rw [← freeBranchCDF_sub_eq_integral_freeDensity hn x hs,
    freeBranchCDF_eq_integral_Iic_freeDensity hn x hs v,
    freeBranchCDF_eq_integral_Iic_freeDensity hn x hs u, hv, hu]

/-- `universalityperturbation2`: (7.3) and (7.9), with the full initial label
window of LSY v4. Allow the variance time a fixed constant factor below
`N^(ω₀-1)`, as required by the decomposition of a given final time. -/
theorem lsy_initial_quantile_remainder_le {N t j A τ ω₀ ω₁ : ℝ}
    (hN : 1 ≤ N) (hω₀ : 0 < ω₀) (hω₁ : ω₁ < ω₀/3) (hτ : 0 < τ) (hA : 0 ≤ A)
    (ht : τ*N^(ω₀-1) ≤ t) (hj : |j| ≤ N^(62*ω₁/60)) :
    0 < ω₀-2*(62*ω₁/60) ∧
      A/t*(j/N)^2 ≤ (A/τ)*N^(-1-(ω₀-2*(62*ω₁/60))) := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hPower : 0 < N^(ω₀-1) := Real.rpow_pos_of_pos hNp _
  have ht₀ : 0 < τ*N^(ω₀-1) := mul_pos hτ hPower
  have hSlack : 0 < ω₀-2*(62*ω₁/60) := by linarith only [hω₀, hω₁]
  have hSq : (j/N)^2 ≤ N^(2*(62*ω₁/60))/N^2 := by
    rw [div_pow, ← sq_abs j]
    apply div_le_div_of_nonneg_right _ (sq_nonneg N)
    calc
      _ ≤ (N^(62*ω₁/60))^2 := pow_le_pow_left₀ (abs_nonneg _) hj 2
      _ = _ := by rw [← Real.rpow_mul_natCast hNp.le]; congr 1; push_cast; ring
  refine ⟨hSlack, ?_⟩
  calc
    _ ≤ (A/(τ*N^(ω₀-1)))*(N^(2*(62*ω₁/60))/N^2) :=
      mul_le_mul (div_le_div_of_nonneg_left hA ht₀ ht) hSq (sq_nonneg _) (by positivity)
    _ = (A/τ)*(N^(2*(62*ω₁/60))/(N^2*N^(ω₀-1))) := by
      field_simp [hτ.ne', hNp.ne', hPower.ne']
    _ = _ := by
      have hN2 : N^2 = N^(2 : ℝ) := by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast N 2).symm
      rw [hN2, ← Real.rpow_add hNp (2 : ℝ) (ω₀-1),
        ← Real.rpow_sub hNp (2*(62*ω₁/60)) (2+(ω₀-1))]
      rw [show 2*(62*ω₁/60)-(2+(ω₀-1)) = -1-(ω₀-2*(62*ω₁/60)) by ring]

end LevyProbe
