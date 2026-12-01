module

public import Gaussian.TruncatedCauchyFlatGrid
public import Gaussian.TruncatedCauchyGridProfile
public import Gaussian.TruncatedCauchyExponentialTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral

/-! Normalization of cutoff smoothing rows whose centers lie in the grid interior. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the omitted continuum mass is
exponentially small when the sample center is separated from the grid's
endpoint cells. -/
theorem integral_truncatedCauchyDensity_outside_le {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {x a b R : ℝ} (hLeft : R < x - a) (hRight : R < b - x) :
    (∫ y in (Ioc a b)ᶜ, truncatedCauchyLebesgueDensity time density cutoff (x - y)) ≤
      2 * Real.exp ((2 * (time : ℝ) * (density : ℝ) - R) / (cutoff : ℝ)) := by
  let p := truncatedCauchyLebesgueDensity time density cutoff
  let A : Set ℝ := {z | R < |z|}
  let B : Set ℝ := {y | R < |x - y|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_abs.measurable
  have hB : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  have hSub : (Ioc a b)ᶜ ⊆ B := by
    intro y hy
    change ¬ (a < y ∧ y ≤ b) at hy
    change R < |x - y|
    by_cases hya : y ≤ a
    · exact (hLeft.trans_le (sub_le_sub_left hya x)).trans_le (le_abs_self _)
    · have hby : b < y := lt_of_not_ge (fun h => hy ⟨lt_of_not_ge hya, h⟩)
      have h : R < y - x := hRight.trans_le (sub_le_sub_right hby.le x)
      rw [show y - x = -(x - y) by ring] at h
      exact h.trans_le (neg_le_abs _)
  obtain ⟨hpNonneg, hpLaw⟩ := truncatedCauchyLebesgueDensity_spec hTime hDensity hCutoff
  have hpInt : Integrable p := (truncatedCauchyLebesgueDensity_mass hTime hDensity hCutoff).1
  have hAffInt : Integrable (fun y => p (x - y)) :=
    volume.measurePreserving_sub_left x |>.integrable_comp_of_integrable hpInt
  have hTranslate : (∫ y in B, p (x - y)) = ∫ y in A, p y := by
    rw [← integral_indicator hB, ← integral_indicator hA]
    have hInd : B.indicator (fun y => p (x - y)) = fun y => A.indicator p (x - y) := by
      funext y
      unfold Set.indicator B A
      rfl
    rw [hInd, integral_sub_left_eq_self _ volume x]
  have hTail := truncatedCauchyLaw_measure_abs_gt_le time density hCutoff R
  change (truncatedCauchyLaw time density cutoff : Measure ℝ) A ≤ _ at hTail
  rw [hpLaw, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hpInt.integrableOn
    (Eventually.of_forall hpNonneg), show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hTail
  calc
    _ ≤ ∫ y in B, p (x - y) := setIntegral_mono_set hAffInt.integrableOn
      (Eventually.of_forall fun y => hpNonneg (x - y)) hSub.eventuallySubset
    _ = ∫ y in A, p y := hTranslate
    _ ≤ _ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hTail

/-- `universalityperturbation2`: sampled row normalization on the
particle grid, with explicit mesh and endpoint errors (LSY v4 (3.102)). -/
theorem abs_sampledTruncatedCauchyKernel_row_sub_one_le {n : ℕ} {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (left : ℝ) {mesh : ℝ} (hMesh : 0 ≤ mesh) (position : Fin n → ℝ) (i : Fin n) {R : ℝ}
    (hLeft : R < position i - left) (hRight : R < left + (n : ℝ) * mesh - position i) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    |(∑ j, sampledTruncatedCauchyKernel time density cutoff left mesh position i j) - 1| ≤
      mesh * (3 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)) +
        2 * Real.exp ((2 * (time : ℝ) * (density : ℝ) - R) / (cutoff : ℝ)) := by
  have h := abs_flatGrid_truncatedCauchyDensity_mass_error hTime hDensity hCutoff
    (position i) left mesh hMesh n
  have ht := integral_truncatedCauchyDensity_outside_le hTime hDensity hCutoff hLeft hRight
  simp only [sampledTruncatedCauchyKernel, flatParticleGrid, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    truncatedCauchyLebesgueDensity time density cutoff (position i - (left + (j : ℝ) * mesh)))]
  exact h.trans (add_le_add le_rfl ht)

end LevyProbe
