module

public import Gaussian.GOESignPrimitive
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Sign primitives of the Hermite modes and the last-mode orthogonality for even GOE. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation3`: the sign primitive of a Hermite mode. -/
def hermiteSignPrimitive (n : ℕ) (x : ℝ) : ℝ := goeSignPrimitive (hermiteFunction n) x

/-- `universalityperturbation3`: the sign primitive differentiates to the Hermite mode. -/
theorem hasDerivAt_hermiteSignPrimitive (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteSignPrimitive n) (hermiteFunction n x) x :=
  hasDerivAt_goeSignPrimitive (integrable_hermiteFunction n) (continuous_hermiteFunction n) x

@[fun_prop]
theorem continuous_hermiteSignPrimitive (n : ℕ) : Continuous (hermiteSignPrimitive n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hermiteSignPrimitive n x).continuousAt

private theorem hermiteFunction_even {n : ℕ} (hn : Even n) (x : ℝ) :
    hermiteFunction n (-x) = hermiteFunction n x := by
  rw [hermiteFunction_neg, hn.neg_one_pow, one_mul]

/-- `universalityperturbation3`: the sign primitive of an even mode has no additive constant. -/
theorem hermiteSignPrimitive_eq_primitive_of_even {n : ℕ} (hn : Even n) (x : ℝ) :
    hermiteSignPrimitive n x = hermitePrimitive n x := by
  have hzero := goeSignPrimitive_zero_of_even (integrable_hermiteFunction n) (hermiteFunction_even hn)
  simpa only [hermiteSignPrimitive, hermitePrimitive, hzero, sub_zero] using
    goeSignPrimitive_sub_eq_intervalIntegral (integrable_hermiteFunction n) x 0

private theorem integrable_deriv_hermiteFunction (n : ℕ) : Integrable (deriv (hermiteFunction n)) := by
  have hcoe : ⇑(SchwartzMap.derivCLM ℝ ℝ (hermiteSchwartzMap n)) = deriv (hermiteFunction n) := by
    funext x
    rw [SchwartzMap.derivCLM_apply, coe_hermiteSchwartzMap]
  rw [← hcoe]
  exact (SchwartzMap.derivCLM ℝ ℝ (hermiteSchwartzMap n)).integrable

/-- `universalityperturbation3`: the sign primitive inverts the derivative ladder. -/
theorem goeSignPrimitive_deriv_hermiteFunction (n : ℕ) (x : ℝ) :
    goeSignPrimitive (deriv (hermiteFunction n)) x = hermiteFunction n x := by
  have h := (hermiteSchwartzMap n).tendsto_cocompact
  simp only [coe_hermiteSchwartzMap] at h
  exact goeSignPrimitive_deriv_eq (fun x => (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt)
    (integrable_deriv_hermiteFunction n) (h.mono_left atTop_le_cocompact) (h.mono_left atBot_le_cocompact) x

private theorem integrable_mul_of_bounded {f g : ℝ → ℝ} (hf : Integrable f) (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) : Integrable fun x => f x * g x := by
  refine (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- `universalityperturbation3`: multiplication by a bounded Hermite sign primitive preserves L1. -/
theorem integrable_mul_hermiteSignPrimitive {f : ℝ → ℝ} (hf : Integrable f) (n : ℕ) :
    Integrable fun x => f x * hermiteSignPrimitive n x :=
  integrable_mul_of_bounded hf (continuous_hermiteSignPrimitive n).measurable
    (norm_goeSignPrimitive_le (integrable_hermiteFunction n))

/-- `universalityperturbation3`: signed products of two Hermite modes are integrable. -/
theorem integrable_hermiteFunction_mul (m n : ℕ) :
    Integrable fun x => hermiteFunction m x * hermiteFunction n x := by
  obtain ⟨C, _, hC⟩ := (hermiteSchwartzMap n).decay 0 0
  refine integrable_mul_of_bounded (integrable_hermiteFunction m) (continuous_hermiteFunction n).measurable
    (C := C) ?_
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, coe_hermiteSchwartzMap] using hC

private theorem integral_derivHermite_mul_signPrimitive (m n : ℕ) :
    (∫ x, deriv (hermiteFunction m) x * hermiteSignPrimitive n x) =
      -(∫ x, hermiteFunction m x * hermiteFunction n x) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := hermiteFunction m) (v := hermiteSignPrimitive n)
    (fun x _ => (hasDerivAt_hermiteFunction m x).differentiableAt.hasDerivAt)
    (fun x _ => hasDerivAt_hermiteSignPrimitive n x)
    (integrable_hermiteFunction_mul m n)
    (integrable_mul_hermiteSignPrimitive (integrable_deriv_hermiteFunction m) n)
    (integrable_mul_hermiteSignPrimitive (integrable_hermiteFunction m) n)
  linarith only [h]

private theorem integral_derivHermite_mul_signPrimitive_ladder (m n : ℕ) :
    (∫ x, deriv (hermiteFunction m) x * hermiteSignPrimitive n x) =
      Real.sqrt ((m : ℝ) / 2) * (∫ x, hermiteFunction (m - 1) x * hermiteSignPrimitive n x) -
        Real.sqrt (((m : ℝ) + 1) / 2) * (∫ x, hermiteFunction (m + 1) x * hermiteSignPrimitive n x) := by
  have hInt (k : ℕ) := integrable_mul_hermiteSignPrimitive (integrable_hermiteFunction k) n
  have hEq (x : ℝ) : deriv (hermiteFunction m) x * hermiteSignPrimitive n x =
      Real.sqrt ((m : ℝ) / 2) * (hermiteFunction (m - 1) x * hermiteSignPrimitive n x) -
        Real.sqrt (((m : ℝ) + 1) / 2) * (hermiteFunction (m + 1) x * hermiteSignPrimitive n x) := by
    rw [deriv_hermiteFunction]
    ring
  rw [integral_congr_ae (Eventually.of_forall hEq), integral_sub ((hInt _).const_mul _) ((hInt _).const_mul _),
    integral_const_mul, integral_const_mul]

/-- `universalityperturbation3`: the sign primitive of the top even mode is orthogonal
against every lower Hermite mode. -/
theorem integral_hermite_mul_signPrimitive_eq_zero_of_even {n : ℕ} (hn : Even n) (m : ℕ) (hm : m < n) :
    (∫ x, hermiteFunction m x * hermiteSignPrimitive n x) = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · let p (x : ℝ) := hermiteFunction 0 x * hermiteSignPrimitive n x
      have hneg (x : ℝ) : p (-x) = -p x := by
        dsimp only [p, hermiteSignPrimitive]
        rw [hermiteFunction_even (by decide : Even 0), goeSignPrimitive_neg_of_even
          (integrable_hermiteFunction n) (hermiteFunction_even hn), mul_neg]
      have hp : Measurable p := ((continuous_hermiteFunction 0).mul (continuous_hermiteSignPrimitive n)).measurable
      have h := integral_map (μ := (volume : Measure ℝ)) measurable_neg.aemeasurable hp.aestronglyMeasurable
      rw [Measure.map_neg_eq_self, integral_congr_ae (Eventually.of_forall hneg), integral_neg] at h
      change (∫ x, p x) = 0
      linarith only [h]
    rcases m with _ | m
    · have h := integral_derivHermite_mul_signPrimitive_ladder 0 n
      rw [integral_derivHermite_mul_signPrimitive, integral_hermiteFunction_mul_hermiteFunction,
        ite_eq_right (by omega : (0 : ℕ) ≠ n)] at h
      simp only [neg_zero, Nat.cast_zero, zero_div, Real.sqrt_zero, zero_mul, zero_add, zero_sub] at h
      have hc : 0 < Real.sqrt ((1 : ℝ) / 2) := Real.sqrt_pos.mpr (by norm_num)
      exact (mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left hc.ne'
    have h := integral_derivHermite_mul_signPrimitive_ladder (m + 1) n
    rw [integral_derivHermite_mul_signPrimitive, integral_hermiteFunction_mul_hermiteFunction,
      ite_eq_right (by omega : m + 1 ≠ n), Nat.add_sub_cancel, ih m (by omega) (by omega), mul_zero,
      zero_sub, neg_zero] at h
    exact (mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'

end LevyProbe
