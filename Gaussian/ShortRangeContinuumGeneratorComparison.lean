module

public import Gaussian.ShortRangeAnnularQuadrature
public import Gaussian.CauchyGeneratorEnvelope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare symmetric sampled jumps to the continuum principal-value generator. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: the annular quadrature together with
symmetric cancellation of the innermost continuum jumps. The two errors
carry one and two spatial derivatives, respectively (LSY v4
(3.139)–(3.144)). -/
theorem abs_shortRangeAnnularGrid_sub_symmetricGenerator_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : ℝ) {mesh error M₁ M₂ density : ℝ} (hMesh : 0 < mesh) (hError : 0 ≤ error)
    (hDensity : 0 ≤ density) (k n : ℕ) (hk : 0 < k) (hSmall : error ≤ (k : ℝ) * mesh / 2)
    (hD₁ : ∀ z, |deriv f z| ≤ M₁) (hD₂ : ∀ z, |iteratedDeriv 2 f z| ≤ M₂)
    (plus minus : ℕ → ℝ)
    (hPlus : ∀ j < n, |plus j - ((k : ℝ) * mesh + ((j + 1 : ℕ) : ℝ) * mesh)| ≤ error)
    (hMinus : ∀ j < n, |minus j - ((k : ℝ) * mesh + ((j + 1 : ℕ) : ℝ) * mesh)| ≤ error) :
    let a := (k : ℝ) * mesh
    let b := a + (n : ℝ) * mesh
    |density * mesh * (∑ j ∈ Finset.range n,
        ((f (x + plus j) - f x) / (plus j)^2 + (f (x - minus j) - f x) / (minus j)^2)) -
      truncatedCauchySymmetricGenerator density b f x| ≤
      density * (2 * ((12 * M₁ * error + 3 * M₁ * mesh) / a) + 2 * M₂ * a) := by
  let a : ℝ := (k : ℝ) * mesh
  let b : ℝ := a + (n : ℝ) * mesh
  let P (z : ℝ) := f (x + z)
  let Q (z : ℝ) := f (x - z)
  let g₁ := shortRangeAnnularIntegrand P
  let g₂ := shortRangeAnnularIntegrand Q
  let G (z : ℝ) := (f (x + z) + f (x - z) - 2 * f x) / z^2
  let E := (12 * M₁ * error + 3 * M₁ * mesh) / a
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hMesh.le)
  have hb : 0 ≤ b := ha.le.trans hab
  have hF (z : ℝ) : HasDerivAt f (deriv f z) z := (hf.differentiable (by decide) z).hasDerivAt
  have hCont : Continuous (deriv f) := hf.continuous_deriv (by decide)
  have hP (z : ℝ) : HasDerivAt P (deriv f (x + z)) z := by
    simpa only [P, Function.comp_def, id_eq, mul_one] using
      (hF (x + z)).comp z ((hasDerivAt_id z).const_add x)
  have hQ (z : ℝ) : HasDerivAt Q (-deriv f (x - z)) z := by
    have hz : HasDerivAt (fun y => x - y) (-1) z := by
      simpa using (hasDerivAt_const z x).fun_sub (hasDerivAt_id z)
    simpa only [Q, Function.comp_def, mul_neg, mul_one] using (hF (x - z)).comp z hz
  have hPlusError := abs_shortRangeAnnularGrid_sub_integral_le hMesh hError k n hk hSmall hP
    (hCont.comp (continuous_const.add continuous_id)) (fun z => hD₁ (x + z)) plus hPlus
  have hMinusError := abs_shortRangeAnnularGrid_sub_integral_le hMesh hError k n hk hSmall hQ
    (hCont.neg.comp (continuous_const.sub continuous_id)) (fun z => by simpa only [abs_neg] using hD₁ (x - z))
    minus hMinus
  have hPair (z : ℝ) : G z = g₁ z + g₂ z := by
    simp only [G, g₁, g₂, P, Q, shortRangeAnnularIntegrand, add_zero, sub_zero, div_eq_mul_inv]
    ring
  have hfMeas := hf.continuous.measurable
  have hMeas : Measurable G := by dsimp [G]; fun_prop
  have hNorm (z : ℝ) (hz : 0 < z) : ‖G z‖ ≤ 2 * M₂ := by
    rw [Real.norm_eq_abs, show G z = (f (x + z) + f (x - z) - 2 * f x) / z^2 from rfl,
      abs_div, abs_of_nonneg (sq_nonneg z)]
    exact (div_le_iff₀ (sq_pos_of_pos hz)).mpr
      (abs_symmetric_second_difference_le hf hz (fun y _ => hD₂ y))
  have hGInt : IntervalIntegrable G volume 0 b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
    exact (integrable_const (μ := volume.restrict (Ioc 0 b)) (2 * M₂)).mono'
      hMeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun z hz => hNorm z hz.1)
  have hGa : IntervalIntegrable G volume 0 a := hGInt.mono (by
    rw [uIcc_of_le ha.le, uIcc_of_le hb]
    exact Icc_subset_Icc_right hab) le_rfl
  have hGab : IntervalIntegrable G volume a b := hGInt.mono (by
    rw [uIcc_of_le hab, uIcc_of_le hb]
    exact Icc_subset_Icc_left ha.le) le_rfl
  have hSmallInt : |∫ z in 0..a, G z| ≤ 2 * M₂ * a := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := G) (a := 0) (b := a)
      (C := 2 * M₂) fun z hz => hNorm z (show z ∈ Ioc 0 a by simpa only [uIoc_of_le ha.le] using hz).1
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos ha] using h
  have hFst : IntervalIntegrable g₁ volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab <|
      ((hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).continuousOn.div
        (continuous_id.pow 2).continuousOn fun z hz => pow_ne_zero _ (ha.trans_le hz.1).ne'
  have hSnd : IntervalIntegrable g₂ volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab <|
      ((hf.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).continuousOn.div
        (continuous_id.pow 2).continuousOn fun z hz => pow_ne_zero _ (ha.trans_le hz.1).ne'
  have hFull : (∫ z in Ioc 0 b, G z) =
      (∫ z in a..b, g₁ z) + (∫ z in a..b, g₂ z) + ∫ z in 0..a, G z := by
    rw [← intervalIntegral.integral_of_le hb, ← intervalIntegral.integral_add_adjacent_intervals hGa hGab]
    have h := intervalIntegral.integral_add hFst hSnd
    rw [show (∫ z in a..b, G z) = ∫ z in a..b, (g₁ z + g₂ z) by simp only [hPair], h]
    ring
  have hSamples : (∑ j ∈ Finset.range n,
        ((f (x + plus j) - f x) / (plus j)^2 + (f (x - minus j) - f x) / (minus j)^2)) =
      ∑ j ∈ Finset.range n, (g₁ (plus j) + g₂ (minus j)) := by
    simp only [g₁, g₂, P, Q, shortRangeAnnularIntegrand, add_zero, sub_zero]
  dsimp only
  rw [hSamples]
  change |density * mesh * (∑ j ∈ Finset.range n, (g₁ (plus j) + g₂ (minus j))) -
    density * (∫ z in Ioc 0 b, G z)| ≤ _
  rw [hFull, mul_assoc density, ← mul_sub, abs_mul, abs_of_nonneg hDensity]
  apply mul_le_mul_of_nonneg_left _ hDensity
  simp only [Finset.sum_add_distrib, mul_add]
  rw [show mesh * (∑ j ∈ Finset.range n, g₁ (plus j)) + mesh * (∑ j ∈ Finset.range n, g₂ (minus j)) -
      ((∫ z in a..b, g₁ z) + (∫ z in a..b, g₂ z) + ∫ z in 0..a, G z) =
      (mesh * (∑ j ∈ Finset.range n, g₁ (plus j)) - ∫ z in a..b, g₁ z) +
      (mesh * (∑ j ∈ Finset.range n, g₂ (minus j)) - ∫ z in a..b, g₂ z) - ∫ z in 0..a, G z by ring]
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hPlusError hMinusError))
    hSmallInt)).trans_eq (by change E + E + 2 * M₂ * a = 2 * E + 2 * M₂ * a; ring)

end LevyProbe
