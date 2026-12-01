module

public import Reduction.Contracts
import Comparison.ResolventHeight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From entry products to normalized trace products

The imaginary part of each normalized trace is the average of the corresponding
imaginary diagonal entries. Distributing the finite product leaves an average
over ordered tuples of indices. Positive heights make every term integrable.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- `gtestimate`: a product of imaginary resolvent entries at fixed spectral parameters. -/
def imaginaryEntryProduct {n m : ℕ} (x : UpperEntries n) (i j : Fin m → Fin n)
    (energy height : Fin m → ℝ) : ℝ :=
  ∏ a, (resolventEntry x (i a) (j a) (energy a) (height a)).im

theorem measurable_imaginaryEntryProduct {n m : ℕ} (i j : Fin m → Fin n)
    (energy height : Fin m → ℝ) (hheight : ∀ a, 0 < height a) :
    Measurable (fun x : UpperEntries n => imaginaryEntryProduct x i j energy height) := by
  unfold imaginaryEntryProduct
  exact Finset.measurable_prod Finset.univ fun a _ =>
    (Complex.continuous_im.comp (continuous_resolventEntry (i a) (j a)
      (energy a) (height a) (hheight a).ne')).measurable

theorem norm_imaginaryEntryProduct_le {n m : ℕ} (x : UpperEntries n) (i j : Fin m → Fin n)
    (energy height : Fin m → ℝ) {B : ℝ}
    (hB : ∀ a, ‖resolventEntry x (i a) (j a) (energy a) (height a)‖ ≤ B) :
    ‖imaginaryEntryProduct x i j energy height‖ ≤ B ^ m := by
  unfold imaginaryEntryProduct
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc
    _ ≤ ∏ _a : Fin m, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun a _ =>
      (Complex.abs_im_le_norm _).trans (hB a))
    _ = _ := by simp

theorem integrable_comp_imaginaryEntryProduct {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {M : Ω → UpperEntries n} (hM : Measurable M)
    (i j : Fin m → Fin n) (energy : Fin m → ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun x => imaginaryEntryProduct (M x) i j energy (fun _ => η)) μ := by
  refine (integrable_const (η⁻¹ ^ m)).mono'
    ((measurable_imaginaryEntryProduct i j energy _ (fun _ => hη)).comp hM).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  exact norm_imaginaryEntryProduct_le (M x) i j energy _ (fun a =>
    norm_resolventEntry_le_inv_height (M x) (i a) (j a) (energy a) hη)

/-- `gtestimate`: the finite average over ordered diagonal tuples, including repetitions. -/
theorem traceProduct_eq_average_diagonalProducts {n m : ℕ} (x : UpperEntries n)
    (u : Fin m → ℝ) (η : ℝ) :
    (∏ a, (traceResolvent x (u a) η).im) =
      (∑ j : Fin m → Fin n, imaginaryEntryProduct x j j u (fun _ => η)) / (n : ℝ) ^ m := by
  classical
  simp_rw [traceResolvent, ← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.im_sum]
  rw [Finset.prod_div_distrib, Fintype.prod_sum]
  simp [imaginaryEntryProduct, diagonalResolvent]

private theorem integral_traceProduct_eq_average {n m : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] (u : Fin m → ℝ) {η : ℝ} (hη : 0 < η) :
    (∫ x, ∏ a, (traceResolvent x (u a) η).im ∂μ) =
      (∑ j : Fin m → Fin n, ∫ x, imaginaryEntryProduct x j j u (fun _ => η) ∂μ) / (n : ℝ) ^ m := by
  simp_rw [traceProduct_eq_average_diagonalProducts]
  rw [integral_div]
  have hint (j : Fin m → Fin n) :
      Integrable (fun x => imaginaryEntryProduct x j j u (fun _ => η)) μ :=
    integrable_comp_imaginaryEntryProduct μ measurable_id j j u hη
  rw [integral_finsetSum _ (fun j _ => hint j)]

/-- `gtestimate`: a bound uniform over diagonal index tuples is preserved by the
normalized trace average. -/
theorem abs_integral_traceProduct_sub_le {n m : ℕ} (hn : 0 < n)
    (μ ν : Measure (UpperEntries n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u : Fin m → ℝ) {η B : ℝ} (hη : 0 < η)
    (hB : ∀ j : Fin m → Fin n,
      |(∫ x, imaginaryEntryProduct x j j u (fun _ => η) ∂μ) -
        (∫ x, imaginaryEntryProduct x j j u (fun _ => η) ∂ν)| ≤ B) :
    |(∫ x, ∏ a, (traceResolvent x (u a) η).im ∂μ) -
      (∫ x, ∏ a, (traceResolvent x (u a) η).im ∂ν)| ≤ B := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [integral_traceProduct_eq_average μ u hη, integral_traceProduct_eq_average ν u hη,
    ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (pow_pos hn' m)]
  apply (div_le_iff₀ (pow_pos hn' m)).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hB j)).trans ?_)
  simp [nsmul_eq_mul, mul_comm]

/-- `gvcompare`: the upper endpoint law is the original Lévy sequence. -/
theorem map_interpolate_one {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) :
    (jointWithGOE law n).map (interpolate p law 1) = levySequence law n := by
  have heq : (interpolate p law 1 : UpperEntries n × UpperEntries n → UpperEntries n) = Prod.fst :=
    funext (interpolate_one p law)
  rw [heq, jointWithGOE, Measure.map_fst_prod, measure_univ, one_smul]

end LevyProbe
