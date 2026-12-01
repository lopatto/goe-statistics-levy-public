module

public import Comparison.DerivativeMass
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating the derivative envelope at the independent start. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- Coordinate test derivatives are continuous through the tested order. -/
theorem continuous_coordinateDerivative {m l d : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ d F) (hld : l ≤ d) (j : Fin l → Fin m) :
    Continuous (fun x => coordinateDerivative F j x) := by
  have hDiff := hF.continuous_iteratedFDeriv (m := l) (by exact_mod_cast hld)
  unfold coordinateDerivative
  exact (ContinuousMultilinearMap.apply ℝ _ _ _).continuous.comp hDiff

/-- The finite derivative mass is measurable throughout the tested order. -/
theorem measurable_testDerivativeSum {m q d : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ d F) (hqd : q ≤ d) : Measurable (testDerivativeSum F q) := by
  classical
  unfold testDerivativeSum
  apply Finset.measurable_sum
  intro l hl
  apply Finset.measurable_sum
  intro b _
  have hlq := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  exact (continuous_coordinateDerivative hF (hlq.trans hqd) b).abs.measurable

/-- The derivative weight remains integrable on any finite-measure
coordinate model inside the larger test box. -/
theorem integrable_abs_coordinateDerivative_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m l d : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ d F) (hld : l ≤ d) (j : Fin l → Fin m)
    {X : Ω → Fin m → ℝ} (hX : Measurable X) {B : ℝ}
    (hbound : ∀ ω, |coordinateDerivative F j (X ω)| ≤ B) :
    Integrable (fun ω => |coordinateDerivative F j (X ω)|) μ := by
  have hcont := continuous_coordinateDerivative hF hld j
  apply (integrable_const B).mono' (hcont.abs.measurable.comp hX).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  simpa only [Real.norm_eq_abs, Function.comp_apply, abs_abs] using hbound ω

/-- Sum all orders of the fixed-height coordinate estimate. -/
theorem integrable_testDerivativeSum_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m q d : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ d F) (hqd : q ≤ d) {X : Ω → Fin m → ℝ} (hX : Measurable X)
    {B : ℝ} (hbound : ∀ l ≤ q, ∀ j : Fin l → Fin m, ∀ ω,
      |coordinateDerivative F j (X ω)| ≤ B) :
    Integrable (fun ω => testDerivativeSum F q (X ω)) μ := by
  classical
  unfold testDerivativeSum
  apply integrable_finsetSum (Finset.range (q+1))
    (f := fun l ω => ∑ j : Fin l → Fin m, |coordinateDerivative F j (X ω)|)
  intro l hl
  have hlq := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  apply integrable_finsetSum Finset.univ
    (f := fun j : Fin l → Fin m => fun ω => |coordinateDerivative F j (X ω)|)
  intro j _
  exact integrable_abs_coordinateDerivative_of_bound hF (hlq.trans hqd) j hX (hbound l hlq j)

/-- A bad event costs its probability multiplied by the deterministic
large-box bound. The derivative mass at the original start contributes
only through its expectation. -/
theorem integral_nonneg_envelope_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {bad : Set Ω} (hbad : MeasurableSet bad)
    (hX : Integrable X μ) (hY : Integrable Y μ) {A R B : ℝ}
    (hX₀ : ∀ ω, 0 ≤ X ω) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hgood : ∀ ω ∉ bad, Y ω ≤ A*X ω+R) (hcap : ∀ ω ∈ bad, Y ω ≤ B) :
    (∫ ω, Y ω ∂μ) ≤ A*(∫ ω, X ω ∂μ)+R+(μ bad).toReal*B := by
  let Z := bad.indicator (fun _ : Ω => B)
  have hZ : Integrable Z μ := (integrable_const B).indicator hbad
  have hXZ : Integrable (fun ω => A*X ω+R+Z ω) μ :=
    ((hX.const_mul A).add (integrable_const R)).add hZ
  have hmono : ∀ ω, Y ω ≤ A*X ω+R+Z ω := by
    intro ω
    by_cases hb : ω ∈ bad
    · rw [show Z ω = B from indicator_of_mem hb _]
      exact (hcap ω hb).trans (le_add_of_nonneg_left (add_nonneg (mul_nonneg hA (hX₀ ω)) hR))
    · rw [show Z ω = 0 from indicator_of_notMem hb _, add_zero]
      exact hgood ω hb
  have hI := integral_mono hY hXZ hmono
  refine hI.trans_eq ?_
  have hXR : Integrable (fun ω => A*X ω+R) μ :=
    (hX.const_mul A).add (integrable_const R)
  rw [show (∫ ω, A*X ω+R+Z ω ∂μ) =
      (∫ ω, A*X ω+R ∂μ)+(∫ ω, Z ω ∂μ) from integral_add hXR hZ]
  rw [show (∫ ω, A*X ω+R ∂μ) =
      (∫ ω, A*X ω ∂μ)+(∫ _ : Ω, R ∂μ) from integral_add (hX.const_mul A) (integrable_const R),
    integral_const_mul, integral_const]
  have hb : ∫ ω, Z ω ∂μ = (μ bad).toReal*B := by
    change (∫ ω, bad.indicator (fun _ : Ω => B) ω ∂μ) = _
    rw [integral_indicator hbad, setIntegral_const]
    rfl
  rw [hb, probReal_univ, one_smul]

end LevyProbe
