module

public import Gaussian.GOESpectralTraceSite
public import Reduction.SpectrumMeasurability
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Bounds and measurability for the actual spectral derivative. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

/-- An entry of a finite spectral multiplier is bounded by the largest
modulus of its spectral coefficients. -/
theorem norm_realSymmetricSpectralMultiplier_entry_le {n : ℕ} (w : UpperEntries n)
    {a : Fin n → ℂ} {C : ℝ} (hC : ∀ k, ‖a k‖ ≤ C) (i j : Fin n) :
    ‖realSymmetricSpectralMultiplier w a i j‖ ≤ C := by
  let b := (symmetricFill_isHermitian w).eigenvectorBasis
  have hRow (l : Fin n) : (∑ k, (b k l)^2) = 1 := by
    simpa [EuclideanSpace.inner_single_right, PiLp.norm_single] using
      b.sum_sq_inner_right (EuclideanSpace.single l (1 : ℝ))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC i)
  have hProd (u v : ℝ) : |u * v| ≤ (u^2 + v^2) / 2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  rw [realSymmetricSpectralMultiplier_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, (((b k i)^2 + (b k j)^2) / 2) * C := by
      refine Finset.sum_le_sum fun k _ => ?_
      change ‖((b k i * b k j : ℝ) : ℂ) * a k‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hProd (b k i) (b k j)) (hC k) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, hRow, hRow]
      ring

/-- A real scalar spectral multiplier has real entries in the manuscript's
real symmetric eigenbasis. -/
theorem ofReal_re_realSymmetricSpectralMultiplier_ofReal {n : ℕ}
    (w : UpperEntries n) (a : Fin n → ℝ) (i j : Fin n) :
    Complex.ofReal ((realSymmetricSpectralMultiplier w (fun k => Complex.ofReal (a k)) i j).re) =
      realSymmetricSpectralMultiplier w (fun k => Complex.ofReal (a k)) i j := by
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im, realSymmetricSpectralMultiplier_apply, Complex.im_sum]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

theorem abs_shiftSpectralStatisticSiteDerivative_le {n : ℕ}
    {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |deriv f x| ≤ C)
    (w : UpperEntries n) (k : UpperIndex n) :
    |shiftSpectralStatisticSiteDerivative f k w| ≤ 2 * C := by
  unfold shiftSpectralStatisticSiteDerivative
  rw [abs_mul]
  have hFactor : |(if k.val.1 = k.val.2 then (1 : ℝ) else 2)| ≤ 2 := by
    split <;> norm_num
  refine mul_le_mul hFactor ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _) (by norm_num)
  exact norm_realSymmetricSpectralMultiplier_entry_le w (fun i => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hC (eigenvalue w i)) k.val.1 k.val.2

/-- The spectral coordinate derivative is measurable as a limit of
measurable difference quotients. -/
theorem measurable_shiftSpectralStatisticSiteDerivative {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {C : ℝ} (hC : ∀ x, |deriv (deriv f) x| ≤ C) (k : UpperIndex n) :
    Measurable (shiftSpectralStatisticSiteDerivative f k) := by
  let S := shiftSpectralStatistic (n := n) f
  let h (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  let Q (j : ℕ) (w : UpperEntries n) := slope (fun u => S (addAtSite w k u)) 0 (h j)
  have hS : Measurable S := measurable_shiftSpectralStatistic hf.continuous.measurable
  have hUpdate (u : ℝ) : Measurable (fun w : UpperEntries n => addAtSite w k u) :=
    Measurable.of_eval fun l => (measurable_pi_apply l).add_const _
  have hQ (j : ℕ) : Measurable (Q j) := by
    unfold Q
    simp only [slope_def_field, sub_zero]
    exact ((hS.comp (hUpdate (h j))).sub (hS.comp (hUpdate 0))).div_const _
  have hJ : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop), ?_⟩
    exact Eventually.of_forall fun j => inv_ne_zero (by positivity : (j : ℝ) + 1 ≠ 0)
  apply measurable_of_tendsto_metrizable hQ
  refine tendsto_pi_nhds.2 fun w => ?_
  exact ((hasDerivAt_iff_tendsto_slope).mp
    (hasDerivAt_shiftSpectralStatistic_addAtSite_zero hf hC w k)).comp hJ

end LevyProbe
