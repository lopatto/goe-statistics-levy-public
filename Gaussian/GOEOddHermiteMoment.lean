module

public import Gaussian.GOEOddHermiteMeasure
public import Gaussian.GOEPfaffianOrderSign
import Gaussian.GOEPfaffianSquaredIntegral

/-! The skew moments on the extended line are the odd skew moment matrix
with its last column given by the full-line Hermite integrals. -/

@[expose] public section

noncomputable section

open MeasureTheory Matrix TauCeti
open scoped Matrix

namespace LevyProbe

@[simp] theorem goeOrderSign_coe_coe (x y : ℝ) :
    goeOrderSign (x : WithTop ℝ) (y : WithTop ℝ) = goeKernelSign x y := by
  simp [goeOrderSign, goeKernelSign]

@[simp] theorem goeOrderSign_coe_top (x : ℝ) : goeOrderSign (x : WithTop ℝ) ⊤ = -(1 / 2) := by
  simp [goeOrderSign]

@[simp] theorem goeOrderSign_top_coe (x : ℝ) : goeOrderSign ⊤ (x : WithTop ℝ) = 1 / 2 := by
  simp [goeOrderSign]

@[simp] theorem goeOrderSign_top_top : goeOrderSign (⊤ : WithTop ℝ) ⊤ = 0 := by
  simp [goeOrderSign]

private theorem measurable_goeOrderSign_prod :
    Measurable (fun z : WithTop ℝ × WithTop ℝ => goeOrderSign z.1 z.2) := by
  unfold goeOrderSign
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const measurable_const)

private theorem integral_goeExtendedMeasure (μ : Measure ℝ) {f : WithTop ℝ → ℝ}
    (hf : Measurable f) (hI : Integrable (fun x : ℝ => f (x : WithTop ℝ)) μ) :
    (∫ x, f x ∂goeExtendedMeasure μ) = (∫ x : ℝ, f (x : WithTop ℝ) ∂μ) + f ⊤ := by
  have hm := (integrable_map_measure hf.aestronglyMeasurable WithTop.measurable_coe.aemeasurable).mpr hI
  rw [goeExtendedMeasure, integral_add_measure hm (integrable_dirac eNorm_lt_top),
    integral_map WithTop.measurable_coe.aemeasurable hf.aestronglyMeasurable, integral_dirac]

private theorem integrable_mul_goeOrderSign
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    {x y : X → WithTop ℝ} (hx : Measurable x) (hy : Measurable y) :
    Integrable (fun z => f z * goeOrderSign (x z) (y z)) μ := by
  refine (hf.norm.mul_const (1 / 2 : ℝ)).mono'
    (hf.aestronglyMeasurable.mul
      (measurable_goeOrderSign_prod.comp (hx.prodMk hy)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul, Real.norm_eq_abs (goeOrderSign _ _)]
  exact mul_le_mul_of_nonneg_left (abs_goeOrderSign_le_half _ _) (norm_nonneg _)

/-- Each pair moment is an integrable product under the extended measure. -/
theorem integrable_goeExtendedPairMoment (n : ℕ) (μ : Measure ℝ)
    (hI : ∀ i : Fin n, Integrable (hermiteFunction i) μ) (i j : Fin (n + 1)) :
    Integrable (fun z : WithTop ℝ × WithTop ℝ =>
      goeExtendedHermite n i z.1 * goeExtendedHermite n j z.2 * goeOrderSign z.1 z.2)
      ((goeExtendedMeasure μ).prod (goeExtendedMeasure μ)) := by
  have hi := integrable_goeExtendedHermite n μ hI i
  have hj := integrable_goeExtendedHermite n μ hI j
  exact integrable_mul_goeOrderSign (hi.mul_prod hj) measurable_fst measurable_snd

/-- The finite skew moment matrix on the augmented oscillator line. -/
def goeExtendedSkewMoment (n : ℕ) (μ : Measure ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => ∫ z : WithTop ℝ × WithTop ℝ,
    goeExtendedHermite n i z.1 * goeExtendedHermite n j z.2 * goeOrderSign z.1 z.2
      ∂((goeExtendedMeasure μ).prod (goeExtendedMeasure μ))

theorem goeExtendedSkewMoment_swap (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ] (i j : Fin (n + 1)) :
    goeExtendedSkewMoment n μ j i = -goeExtendedSkewMoment n μ i j := by
  let ν := goeExtendedMeasure μ
  let e := MeasurableEquiv.prodComm (α := WithTop ℝ) (β := WithTop ℝ)
  have he : MeasurePreserving e (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  unfold goeExtendedSkewMoment
  simp only [Matrix.of_apply]
  rw [← he.integral_comp' (fun z => goeExtendedHermite n j z.1 * goeExtendedHermite n i z.2 *
    goeOrderSign z.1 z.2), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  change goeExtendedHermite n j z.2 * goeExtendedHermite n i z.1 * goeOrderSign z.2 z.1 =
    -(goeExtendedHermite n i z.1 * goeExtendedHermite n j z.2 * goeOrderSign z.1 z.2)
  rw [goeOrderSign_swap]
  ring

private theorem goeExtendedSkewMoment_apply_eq_iterated (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (hI : ∀ i : Fin n, Integrable (hermiteFunction i) μ) (i j : Fin (n + 1)) :
    goeExtendedSkewMoment n μ i j = ∫ x, goeExtendedHermite n i x *
      (∫ y, goeOrderSign x y * goeExtendedHermite n j y ∂goeExtendedMeasure μ) ∂goeExtendedMeasure μ := by
  unfold goeExtendedSkewMoment
  rw [Matrix.of_apply, integral_prod _ (integrable_goeExtendedPairMoment n μ hI i j)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

private theorem integral_goeExtendedInner_castSucc (n : ℕ) (μ : Measure ℝ)
    (hI : ∀ i : Fin n, Integrable (hermiteFunction i) μ) (x : WithTop ℝ) (j : Fin n) :
    (∫ y, goeOrderSign x y * goeExtendedHermite n j.castSucc y ∂goeExtendedMeasure μ) =
      ∫ y : ℝ, goeOrderSign x (y : WithTop ℝ) * hermiteFunction j y ∂μ := by
  have hMeas : Measurable (goeOrderSign x) :=
    measurable_goeOrderSign_prod.comp measurable_prodMk_left
  have hComp : Integrable (fun y : ℝ => goeOrderSign x (y : WithTop ℝ) * hermiteFunction j y) μ := by
    simpa only [mul_comm] using integrable_mul_goeOrderSign (hI j) measurable_const WithTop.measurable_coe
  rw [integral_goeExtendedMeasure μ (f := fun y => goeOrderSign x y * goeExtendedHermite n j.castSucc y)
    (hMeas.mul (measurable_goeExtendedHermite n j.castSucc))]
  · simp
  · simpa only [goeExtendedHermite_castSucc_coe] using hComp

private theorem integral_goeExtendedInner_last (n : ℕ) (μ : Measure ℝ) (x : WithTop ℝ) :
    (∫ y, goeOrderSign x y * goeExtendedHermite n (Fin.last n) y ∂goeExtendedMeasure μ) =
      goeOrderSign x ⊤ * (-2) := by
  have hMeas : Measurable (goeOrderSign x) :=
    measurable_goeOrderSign_prod.comp measurable_prodMk_left
  rw [integral_goeExtendedMeasure μ (f := fun y => goeOrderSign x y * goeExtendedHermite n (Fin.last n) y)
    (hMeas.mul (measurable_goeExtendedHermite n (Fin.last n)))]
  · simp
  · simp

/-- The upper block of augmented moments is the exact original skew moment,
with no added-point terms. -/
theorem goeExtendedSkewMoment_castSucc_castSucc (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (hI : ∀ i : Fin n, Integrable (hermiteFunction i) μ) (i j : Fin n) :
    goeExtendedSkewMoment n μ i.castSucc j.castSucc =
      ∫ x : ℝ, hermiteFunction i x * (∫ y : ℝ, goeKernelSign x y * hermiteFunction j y ∂μ) ∂μ := by
  rw [goeExtendedSkewMoment_apply_eq_iterated n μ hI]
  simp_rw [integral_goeExtendedInner_castSucc n μ hI]
  have hInner : Measurable (fun x : WithTop ℝ =>
      ∫ y : ℝ, goeOrderSign x (y : WithTop ℝ) * hermiteFunction j y ∂μ) := by
    have h : Measurable (fun z : WithTop ℝ × ℝ =>
        goeOrderSign z.1 (z.2 : WithTop ℝ) * hermiteFunction j z.2) :=
      (measurable_goeOrderSign_prod.comp (measurable_fst.prodMk
        (WithTop.measurable_coe.comp measurable_snd))).mul
        ((continuous_hermiteFunction j.val).measurable.comp measurable_snd)
    exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hProd : Integrable (fun z : ℝ × ℝ => hermiteFunction i z.1 *
      hermiteFunction j z.2 * goeOrderSign (z.1 : WithTop ℝ) (z.2 : WithTop ℝ)) (μ.prod μ) :=
    integrable_mul_goeOrderSign ((hI i).mul_prod (hI j))
      (WithTop.measurable_coe.comp measurable_fst) (WithTop.measurable_coe.comp measurable_snd)
  rw [integral_goeExtendedMeasure μ (f := fun x => goeExtendedHermite n i.castSucc x *
    (∫ y : ℝ, goeOrderSign x (y : WithTop ℝ) * hermiteFunction j y ∂μ))
    ((measurable_goeExtendedHermite n i.castSucc).mul hInner)]
  · simp
  · have hIt := hProd.integral_prod_left
    apply hIt.congr
    filter_upwards with x
    rw [goeExtendedHermite_castSucc_coe, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring

/-- The terminal augmented column contains the full-line Hermite moments. -/
theorem goeExtendedSkewMoment_castSucc_last (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (hI : ∀ i : Fin n, Integrable (hermiteFunction i) μ) (i : Fin n) :
    goeExtendedSkewMoment n μ i.castSucc (Fin.last n) = ∫ x : ℝ, hermiteFunction i x ∂μ := by
  rw [goeExtendedSkewMoment_apply_eq_iterated n μ hI]
  simp_rw [integral_goeExtendedInner_last]
  have hMeas : Measurable (fun x : WithTop ℝ => goeOrderSign x ⊤) :=
    measurable_goeOrderSign_prod.comp measurable_prodMk_right
  have hComp : Integrable (fun x : ℝ => goeExtendedHermite n i.castSucc (x : WithTop ℝ) *
      (goeOrderSign (x : WithTop ℝ) ⊤ * (-2))) μ := by
    simpa using hI i
  rw [integral_goeExtendedMeasure μ (f := fun x => goeExtendedHermite n i.castSucc x * (goeOrderSign x ⊤ * (-2)))
    ((measurable_goeExtendedHermite n i.castSucc).mul (hMeas.mul_const _)) hComp]
  simp

theorem goeExtendedSkewMoment_last_castSucc (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (hI : ∀ i : Fin n, Integrable (hermiteFunction i) μ) (i : Fin n) :
    goeExtendedSkewMoment n μ (Fin.last n) i.castSucc = -(∫ x : ℝ, hermiteFunction i x ∂μ) := by
  rw [goeExtendedSkewMoment_swap n μ i.castSucc (Fin.last n), goeExtendedSkewMoment_castSucc_last n μ hI]

@[simp] theorem goeExtendedSkewMoment_diag (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ] (i : Fin (n + 1)) :
    goeExtendedSkewMoment n μ i i = 0 := by
  linarith only [goeExtendedSkewMoment_swap n μ i i]

end LevyProbe
