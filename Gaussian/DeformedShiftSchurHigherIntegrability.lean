module

public import Gaussian.DeformedShiftDenominatorRowMoments
public import Gaussian.DeformedShiftDenominatorConditioning
import Gaussian.GOEConditioning

/-! All fixed positive Schur moments exist under the actual Gaussian
deformation, with no additional spectral hypothesis. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LevyProbe

/-- The conditional Gaussian row estimate provides every finite positive
integer moment of the true centered Schur fluctuation. -/
theorem memLp_gaussianSchurFluctuation_empty_nat_of_ne
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    MemLp (fun w => gaussianSchurFluctuation w t i ∅ z.re z.im) k (gaussianFrom u t) := by
  let a := |z.im|
  have ha := abs_pos.mpr hz
  have hn := Nat.zero_lt_of_lt i.isLt
  have hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ a⁻¹ :=
    (Complex.abs_im_le_norm _).trans (norm_deformedFreeStieltjesComplex_le_inv_abs_height hn u ht hz)
  have h := (integral_norm_pow_gaussianSchurFluctuation_le_of_nativeMinor u hu i ht hz hk
    (M := a⁻¹) (K := 0) (inv_nonneg.mpr ha.le) le_rfl (G := ∅) MeasurableSet.empty hFree (by simp)).1
  refine (integrable_norm_rpow_iff (p := (k : ℝ≥0∞))
    (measurable_gaussianSchurFluctuation t i ∅ z.re z.im hz).aestronglyMeasurable
    (by simpa using hk.ne') (by simp)).1 ?_
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast] using h

/-- The actual Schur denominator is a bounded minor term plus the two
genuine Gaussian contributions, so all fixed powers are integrable. -/
theorem memLp_deformedShiftSchurDenominator_nat_of_ne
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    MemLp (fun w => deformedShiftSchurDenominator w i z.re z.im) k (gaussianFrom u t) := by
  let μ := gaussianFrom u t
  let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let d (w : UpperEntries n) := (gaussianDiagonalIncrement u w i : ℂ)
  let Q (w : UpperEntries n) := gaussianSchurFluctuation w t i ∅ z.re z.im
  let v := z-(symmetricFill u i i : ℂ)
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hm : MemLp m k μ := (memLp_const (|z.im|⁻¹ : ℝ)).of_le
    (measurable_normalizedMinorResolventTrace i z.re hz).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (by positivity)]; exact
      norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz)
  have hd : MemLp d k μ :=
    ((memLp_gaussianFrom_coordinate u t (rowUpperIndex i i) (by simp)).sub
      (memLp_const (symmetricFill u i i))).ofReal
  have hQ : MemLp Q k μ := memLp_gaussianSchurFluctuation_empty_nat_of_ne u hu i ht hz hk
  have he (w : UpperEntries n) :
      deformedShiftSchurDenominator w i z.re z.im = v+(t : ℂ)*m w-d w+Q w := by
    simpa only [v,m,d,Q,Complex.re_add_im] using
      deformedShiftSchurDenominator_eq_minor_add_fluctuation u w i t z.re hz
  exact (memLp_congr_ae (ae_of_all _ he)).2 ((((memLp_const v).add (hm.const_mul _)).sub hd).add hQ)

end LevyProbe
