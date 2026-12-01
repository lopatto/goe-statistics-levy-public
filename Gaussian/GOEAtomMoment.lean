module

public import Gaussian.GOEHermiteSkewMatrix
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-! Inserting finitely many atoms into the oscillator measure gives an exact
quadratic update to the Hermite skew moments. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set TauCeti
open scoped BigOperators ENNReal Matrix NNReal

namespace LevyProbe

/-- Lebesgue measure with equal masses inserted at the specified points.
The list may have coincidences. -/
def goeAtomMeasure {k : ℕ} (a : Fin k → ℝ) (t : ℝ≥0) : Measure ℝ :=
  volume + ∑ j, (t : ℝ≥0∞) • Measure.dirac (a j)

private theorem integrable_goeDirac_smul (f : ℝ → ℝ) (a : ℝ) (t : ℝ≥0) :
    Integrable f ((t : ℝ≥0∞) • Measure.dirac a) :=
  (integrable_dirac (eNorm_lt_top : ‖f a‖ₑ < ∞)).smul_measure ENNReal.coe_ne_top

/-- One integral against the perturbed measure is its continuous part plus
the weighted evaluations at the inserted points. -/
theorem integral_goeAtomMeasure {k : ℕ} (a : Fin k → ℝ) (t : ℝ≥0)
    {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x, f x ∂goeAtomMeasure a t) = (∫ x, f x) + (t : ℝ) * ∑ j, f (a j) := by
  have hD (j : Fin k) (_ : j ∈ (Finset.univ : Finset (Fin k))) :=
    integrable_goeDirac_smul f (a j) t
  rw [goeAtomMeasure, integral_add_measure hf (integrable_finsetSum_measure.2 hD),
    integral_finsetSum_measure hD]
  simp only [integral_smul_measure, ENNReal.coe_toReal, integral_dirac, smul_eq_mul, Finset.mul_sum]

private theorem abs_goeSign_le_half (x y : ℝ) : |goeKernelSign x y| ≤ 1 / 2 := by
  unfold goeKernelSign
  split_ifs <;> norm_num

private theorem measurable_goeSign_right (x : ℝ) :
    Measurable (goeKernelSign x) := by
  unfold goeKernelSign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

private theorem measurable_goeSign_left (y : ℝ) :
    Measurable (fun x => goeKernelSign x y) := by
  have h : (fun x => goeKernelSign x y) = fun x => -goeKernelSign y x := by
    funext x
    exact goeKernelSign_swap y x
  rw [h]
  exact (measurable_goeSign_right y).neg

private theorem integrable_goeSign_hermite_right (x : ℝ) (n : ℕ) :
    Integrable (fun y => goeKernelSign x y * hermiteFunction n y) := by
  refine ((integrable_hermiteFunction n).norm.const_mul (1 / 2)).mono'
    ((measurable_goeSign_right x).mul (continuous_hermiteFunction n).measurable).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul, Real.norm_eq_abs (goeKernelSign x y)]
  exact mul_le_mul_of_nonneg_right (abs_goeSign_le_half x y) (norm_nonneg _)

private theorem integrable_goeSign_hermite_left (y : ℝ) (n : ℕ) :
    Integrable (fun x => hermiteFunction n x * goeKernelSign x y) := by
  refine (integrable_goeSign_hermite_right y n).neg.congr (Filter.Eventually.of_forall fun x => ?_)
  change -(goeKernelSign y x * hermiteFunction n x) = hermiteFunction n x * goeKernelSign x y
  rw [goeKernelSign_swap y x]
  ring

private theorem integral_goeSign_hermite_left (y : ℝ) (n : ℕ) :
    (∫ x, hermiteFunction n x * goeKernelSign x y) = -hermiteSignPrimitive n y := by
  unfold hermiteSignPrimitive goeSignPrimitive
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [goeKernelSign_swap y x]
  ring

/-- The Hermite skew Gram matrix for the atom-perturbed oscillator measure. -/
def goeAtomHermiteSkewMoment {k : ℕ} (n : ℕ) (a : Fin k → ℝ) (t : ℝ≥0) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ x, hermiteFunction i x *
    (∫ y, goeKernelSign x y * hermiteFunction j y ∂goeAtomMeasure a t) ∂goeAtomMeasure a t

/-- `universalityperturbation2`: the exact continuous, mixed and purely
atomic contributions to the Hermite skew moments. -/
theorem goeAtomHermiteSkewMoment_apply {k : ℕ} (n : ℕ) (a : Fin k → ℝ) (t : ℝ≥0) (i j : Fin n) :
    goeAtomHermiteSkewMoment n a t i j =
      hermiteSkewMomentMatrix n i j +
      (t : ℝ) * ((∑ l, hermiteFunction i (a l) * hermiteSignPrimitive j (a l)) -
        ∑ l, hermiteSignPrimitive i (a l) * hermiteFunction j (a l)) +
      (t : ℝ) ^ 2 * ∑ l, ∑ m, hermiteFunction i (a l) * goeKernelSign (a l) (a m) * hermiteFunction j (a m) := by
  let G (x : ℝ) := hermiteFunction i x *
    (hermiteSignPrimitive j x + (t : ℝ) * ∑ m, goeKernelSign x (a m) * hermiteFunction j (a m))
  let H (m : Fin k) (x : ℝ) :=
    hermiteFunction i x * goeKernelSign x (a m) * hermiteFunction j (a m)
  have hH (m : Fin k) : Integrable (H m) :=
    (integrable_goeSign_hermite_left (a m) i).mul_const _
  have hG : G = fun x => hermiteFunction i x * hermiteSignPrimitive j x +
      (t : ℝ) * ∑ m, H m x := by
    funext x
    unfold G H
    simp only [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hInt₁ := integrable_mul_hermiteSignPrimitive (integrable_hermiteFunction i) j
  have hSum : Integrable (fun x => ∑ m, H m x) :=
    integrable_finsetSum Finset.univ fun m _ => hH m
  have hInt : Integrable G := hG ▸ hInt₁.add (hSum.const_mul (t : ℝ))
  have hAtom (x : ℝ) :
      (∫ y, goeKernelSign x y * hermiteFunction j y ∂goeAtomMeasure a t) =
        hermiteSignPrimitive j x + (t : ℝ) * ∑ m, goeKernelSign x (a m) * hermiteFunction j (a m) :=
    integral_goeAtomMeasure a t (integrable_goeSign_hermite_right x j)
  unfold goeAtomHermiteSkewMoment
  simp only [Matrix.of_apply, hAtom]
  change (∫ x, G x ∂goeAtomMeasure a t) = _
  rw [integral_goeAtomMeasure a t hInt, hG,
    integral_add hInt₁ (hSum.const_mul (t : ℝ)), integral_const_mul,
    integral_finsetSum Finset.univ (fun m _ => hH m)]
  have hHIntegral (m : Fin k) :
      (∫ x, H m x) = -(hermiteSignPrimitive i (a m) * hermiteFunction j (a m)) := by
    unfold H
    rw [integral_mul_const, integral_goeSign_hermite_left, neg_mul]
  unfold hermiteSkewMomentMatrix
  simp only [Matrix.of_apply, hHIntegral, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  simp_rw [show ∀ l : Fin k, (t : ℝ) * ∑ m, H m (a l) = ∑ m, (t : ℝ) * H m (a l) from
    fun l => Finset.mul_sum _ _ _]
  simp only [← Finset.mul_sum]
  unfold H
  ring

end LevyProbe
