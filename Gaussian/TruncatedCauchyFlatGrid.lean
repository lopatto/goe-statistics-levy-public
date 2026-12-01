module

public import Gaussian.ShortRangeFlatGridQuadrature
public import Gaussian.TruncatedCauchyDerivativeProfile
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral

/-! Sampling the normalized continuum kernel on the flat particle grid. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: the mass of the sampled continuum kernel
differs from one by an explicit `mesh / time` error and the mass outside
the endpoint cells (LSY v4 (3.102)). For a grid of density `N * density`,
the mesh is `1 / (N * density)`. -/
theorem abs_flatGrid_truncatedCauchyDensity_mass_error {time density cutoff : ℝ≥0}
    (hTime : 0 < time) (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (x a h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
    let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
    let p := truncatedCauchyLebesgueDensity time density cutoff
    |h * (∑ k ∈ Finset.range n, p (x - (a + (k : ℝ) * h))) - 1| ≤
      h * (3 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)) +
        ∫ y in (Ioc a (a + (n : ℝ) * h))ᶜ, p (x - y) := by
  let γ := Real.toNNReal (Real.pi * (density : ℝ) * (time : ℝ))
  let u := 2 * (time : ℝ) * (density : ℝ) / (cutoff : ℝ)
  let C := 3 * Real.exp (u * (Real.pi + 1)) / (γ : ℝ)
  let p := truncatedCauchyLebesgueDensity time density cutoff
  let f (y : ℝ) := p (x - y)
  let g (y : ℝ) := -deriv p (x - y)
  have hγ : 0 < γ := by
    unfold γ
    exact Real.toNNReal_pos.mpr (by positivity)
  have hp : ContDiff ℝ (↑(⊤ : ℕ∞)) p :=
    contDiff_truncatedCauchyLebesgueDensity hTime hDensity hCutoff
  have hgCont : Continuous g := (hp.continuous_deriv (by simp)).neg.comp (continuous_const.sub continuous_id)
  have hg (y : ℝ) : HasDerivAt f (g y) y := by
    have hOuter := (hp.differentiable (by simp) (x - y)).hasDerivAt
    have hInner : HasDerivAt (fun z => x - z) (-1) y := by
      simpa using (hasDerivAt_const y x).fun_sub (hasDerivAt_id y)
    simpa only [f, g, Function.comp_def, mul_neg, mul_one] using hOuter.comp y hInner
  have hNonneg : ∀ y, 0 ≤ f y := fun y =>
    (truncatedCauchyLebesgueDensity_spec hTime hDensity hCutoff).1 (x - y)
  have hpMass := truncatedCauchyLebesgueDensity_mass hTime hDensity hCutoff
  have hfInt : Integrable f := volume.measurePreserving_sub_left x |>.integrable_comp_of_integrable hpMass.1
  have hfMass : (∫ y, f y) = 1 := by
    change (∫ y, p (x - y)) = _
    rw [integral_sub_left_eq_self p volume x]
    exact hpMass.2
  let w (y : ℝ) := cauchyPDFReal 0 γ (x - y)
  have hwInt : Integrable w :=
    volume.measurePreserving_sub_left x |>.integrable_comp_of_integrable (integrable_cauchyPDFReal 0)
  have hwMass : (∫ y, w y) = 1 := by
    change (∫ y, cauchyPDFReal 0 γ (x - y)) = _
    rw [integral_sub_left_eq_self _ volume x, integral_cauchyPDFReal_eq_one 0 hγ.ne']
  have hBound (y : ℝ) : |g y| ≤ C * w y := by
    have haveDerivative := abs_iteratedDeriv_truncatedCauchyLebesgueDensity_le
      hTime hDensity hCutoff 1 (x - y)
    simpa only [g, p, C, w, γ, u, abs_neg, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one,
      pow_one, div_eq_mul_inv, one_mul, mul_assoc] using haveDerivative
  have hgInt : Integrable g := (hwInt.const_mul C).mono' hgCont.aestronglyMeasurable <|
    Eventually.of_forall fun y => (Real.norm_eq_abs (g y)).symm ▸ hBound y
  have hTotal : (∫ y, |g y|) ≤ C := by
    have hb := integral_mono hgInt.abs (hwInt.const_mul C) hBound
    rwa [integral_const_mul, hwMass, mul_one] at hb
  have hs := abs_flatGrid_sum_sub_mass_le a h hh n hg hgCont hfInt hgInt hNonneg
  rw [hfMass] at hs
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hTotal hh) le_rfl)

end LevyProbe
