module

public import Local.BulkSpectralVariation
public import Local.BulkMinorPowerMean
public import Limiting.BulkCompactWindow
import Comparison.ExpectationBounds
import Gaussian.GOEStart

/-! The manuscript's one-point event and its deterministic transport estimates. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace LevyProbe

/-- The pointwise bulk good event contains the diagonal and trace controls
and the deterministic scalar fixed-point condition. -/
def bulkPointGood {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (E η κ : ℝ) : Set (UpperEntries n) :=
  let z := (E : ℂ)+Complex.I*(η : ℂ)
  {x | ‖traceResolvent x E η-stieltjes α z‖ ≤ (n : ℝ)^(-κ) ∧
    (∀ j : Fin n, ‖diagonalResolvent x j E η‖ ≤ (Real.log n)^(30/(α-1))) ∧
    ∀ j : Fin n, ‖bulkDiagonalPowerMean p law j E η (α/2)-fixedPoint α z‖ ≤ (n : ℝ)^(-κ)}

theorem measurableSet_bulkPointGood {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (E η κ : ℝ) (hη : 0 < η) :
    MeasurableSet (bulkPointGood (n := n) p law E η κ) := by
  let z := (E : ℂ)+Complex.I*(η : ℂ)
  have htrace : Continuous (fun x : UpperEntries n => ‖traceResolvent x E η-stieltjes α z‖) :=
    ((continuous_traceResolvent E η hη.ne').sub continuous_const).norm
  have hdiag (j : Fin n) : Continuous (fun x : UpperEntries n => ‖diagonalResolvent x j E η‖) :=
    (continuous_resolventEntry j j E η hη.ne').norm
  let A : Set (UpperEntries n) :=
    {x | ‖traceResolvent x E η-stieltjes α z‖ ≤ (n : ℝ)^(-κ)}
  let B (j : Fin n) : Set (UpperEntries n) :=
    {x | ‖diagonalResolvent x j E η‖ ≤ (Real.log n)^(30/(α-1))}
  let D (j : Fin n) : Set (UpperEntries n) :=
    {x | ‖bulkDiagonalPowerMean p law j E η (α/2)-fixedPoint α z‖ ≤ (n : ℝ)^(-κ)}
  have hEq : bulkPointGood (n := n) p law E η κ = A ∩ ((⋂ j, B j) ∩ (⋂ j, D j)) := by
    ext x
    simp only [bulkPointGood, A, B, D, z, mem_setOf_eq, mem_inter_iff, mem_iInter]
  have hA : MeasurableSet A := measurableSet_le htrace.measurable measurable_const
  have hB (j : Fin n) : MeasurableSet (B j) :=
    measurableSet_le (hdiag j).measurable measurable_const
  have hD (j : Fin n) : MeasurableSet (D j) :=
    measurableSet_le (show Measurable (fun _ : UpperEntries n =>
      ‖bulkDiagonalPowerMean p law j E η (α/2)-fixedPoint α z‖) from measurable_const)
      measurable_const
  rw [hEq]
  exact hA.inter ((MeasurableSet.iInter hB).inter (MeasurableSet.iInter hD))

theorem norm_bulkDiagonalPowerMean_sub_spectral_le {α r : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (j : Fin n) (E E' η η' : ℝ) (hη : 0 < η) (hη' : 0 < η')
    (hr : 0 < r) (hr₁ : r < 1) :
    ‖bulkDiagonalPowerMean p law j E η r-bulkDiagonalPowerMean p law j E' η' r‖ ≤
      4*(‖((E : ℂ)+Complex.I*(η : ℂ))-((E' : ℂ)+Complex.I*(η' : ℂ))‖/(η*η'))^r := by
  let μ := removedLaw p law n
  let f (e h : ℝ) (x : UpperEntries n) := shiftedPower r 0 (diagonalResolvent x j e h)
  have hi (e h : ℝ) (hh : 0 < h) : Integrable (f e h) μ :=
    (integrable_const (μ := μ) (h^(-r))).mono'
      (continuous_shiftedPower_diagonal j e h r 0 hh le_rfl).aestronglyMeasurable
      (ae_of_all _ fun x => norm_shiftedPower_diagonal_le x j e h r hh hr.le)
  change ‖(∫ x, f E η x ∂μ)-∫ x, f E' η' x ∂μ‖ ≤ _
  rw [← integral_sub (hi E η hη) (hi E' η' hη')]
  let C := 4*(‖((E : ℂ)+Complex.I*(η : ℂ))-((E' : ℂ)+Complex.I*(η' : ℂ))‖/(η*η'))^r
  calc
    _ ≤ C*μ.real Set.univ := by
      refine norm_integral_le_of_norm_le_const (μ := μ) (C := C)
        (f := fun x : UpperEntries n => f E η x-f E' η' x) (ae_of_all _ fun x => ?_)
      let a := diagonalResolvent x j E η
      let b := diagonalResolvent x j E' η'
      have ha : 0 ≤ (-Complex.I*a).re := by
        simpa [a, neg_mul, Complex.mul_re] using (diagonalResolvent_im_pos x j E η hη).le
      have hb : 0 ≤ (-Complex.I*b).re := by
        simpa [b, neg_mul, Complex.mul_re] using (diagonalResolvent_im_pos x j E' η' hη').le
      have h := norm_cpow_real_sub_le_on_right hr hr₁ ha hb
      rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul] at h
      simp only [f, shiftedPower, Complex.ofReal_zero, add_zero]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_diagonalResolvent_sub_spectral_le x j E E' η η' hη hη') hr.le
    _ = _ := by rw [probReal_univ,mul_one]

/-- Positive probability of the pointwise good event implies its deterministic
fixed-point condition, simultaneously at every diagonal. -/
theorem bulkPointGood_mean_of_positive_probability {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n : ℕ} (E η κ : ℝ) (hProb : (removedLaw p law n).real (bulkPointGood p law E η κ)ᶜ < 1) :
    ∀ j : Fin n, ‖bulkDiagonalPowerMean p law j E η (α/2) -
      fixedPoint α ((E : ℂ)+Complex.I*(η : ℂ))‖ ≤ (n : ℝ)^(-κ) := by
  have hne : (bulkPointGood (n := n) p law E η κ).Nonempty := by
    by_contra hn
    have hempty := Set.not_nonempty_iff_eq_empty.mp hn
    rw [hempty, compl_empty, probReal_univ] at hProb
    exact (lt_irrefl _ hProb)
  obtain ⟨x,hx⟩ := hne
  exact hx.2.2

/-- A previous bulk event bounds the mean imaginary trace after a
spectral displacement, with only its probability charged off the event. -/
theorem abs_expectedImTrace_sub_of_bulkPointGood {α : ℝ} (hα : 0 < α) (hα₂ : α < 2)
    (p : Cutoffs α) (law : EntryLaw α) {n : ℕ} (hn : 0 < n)
    (E E₀ η η₀ κ : ℝ) (hη : 0 < η) (hη₀ : 0 < η₀) :
    let z := (E : ℂ)+Complex.I*(η : ℂ)
    let z₀ := (E₀ : ℂ)+Complex.I*(η₀ : ℂ)
    let μ := removedLaw p law n
    |(∫ x, (traceResolvent x E η).im ∂μ)-(stieltjes α z).im| ≤
      (n : ℝ)^(-κ)+2*(‖z-z₀‖/(η*η₀))+
        (η⁻¹+|(stieltjes α z).im|)*μ.real (bulkPointGood p law E₀ η₀ κ)ᶜ := by
  intro z z₀ μ
  let m := fun x : UpperEntries n => traceResolvent x E η
  let m₀ := fun x : UpperEntries n => traceResolvent x E₀ η₀
  let f := fun x : UpperEntries n => (m x).im-(stieltjes α z).im
  let L := ‖z-z₀‖/(η*η₀)
  let S := bulkPointGood (n := n) p law E₀ η₀ κ
  let R := (n : ℝ)^(-κ)
  have hzIm : z.im = η := by simp [z,Complex.mul_im]
  have hz₀Im : z₀.im = η₀ := by simp [z₀,Complex.mul_im]
  have hL : 0 ≤ L := div_nonneg (norm_nonneg _) (mul_nonneg hη.le hη₀.le)
  have hR : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hI : Integrable (fun x => (m x).im) μ :=
    (integrable_const (η⁻¹)).mono'
      (Complex.continuous_im.comp (continuous_traceResolvent E η hη.ne')).aestronglyMeasurable
      (ae_of_all _ fun x => (Complex.abs_im_le_norm _).trans (norm_traceResolvent_le_inv_height hn x E η hη))
  have hConst : (∫ _x : UpperEntries n, (stieltjes α z).im ∂μ) = (stieltjes α z).im := by
    rw [integral_const, probReal_univ, one_smul]
  have hIeq : (∫ x, f x ∂μ) = (∫ x, (m x).im ∂μ)-(stieltjes α z).im := by
    change (∫ x, (m x).im-(stieltjes α z).im ∂μ) = _
    rw [show (∫ x, (m x).im-(stieltjes α z).im ∂μ) =
      (∫ x, (m x).im ∂μ)-(∫ _x : UpperEntries n, (stieltjes α z).im ∂μ)
      from integral_sub hI (integrable_const _),hConst]
  have hs : ‖stieltjes α z₀-stieltjes α z‖ ≤ L := by
    have h := norm_stieltjes_sub_le hα hα₂ (hzIm ▸ hη) (hz₀Im ▸ hη₀)
    simpa only [norm_sub_rev, hzIm, hz₀Im, L] using h
  have hgood (x : UpperEntries n) (hx : x ∉ Sᶜ) : ‖f x‖ ≤ R+2*L := by
    have hx' : x ∈ S := not_not.mp hx
    have h0 : ‖m₀ x-stieltjes α z₀‖ ≤ R := hx'.1
    have h1 : ‖m x-m₀ x‖ ≤ L := norm_traceResolvent_sub_spectral_le hn x E E₀ η η₀ hη hη₀
    have hsum : ‖m x-stieltjes α z‖ ≤ R+2*L := by
      have he : m x-stieltjes α z =
          (m x-m₀ x)+((m₀ x-stieltjes α z₀)+(stieltjes α z₀-stieltjes α z)) := by abel
      rw [he]
      have hh := (norm_add_le _ _).trans (add_le_add h1
        ((norm_add_le _ _).trans (add_le_add h0 hs)))
      linarith only [hh]
    simpa only [f, Real.norm_eq_abs, Complex.sub_im] using
      (Complex.abs_im_le_norm (m x-stieltjes α z)).trans hsum
  have hAll (x : UpperEntries n) : ‖f x‖ ≤ η⁻¹+|(stieltjes α z).im| := by
    unfold f
    rw [Real.norm_eq_abs]
    refine (abs_sub_le (m x).im 0 (stieltjes α z).im).trans ?_
    simpa only [sub_zero, zero_sub, abs_neg] using
      (add_le_add ((Complex.abs_im_le_norm (m x)).trans (norm_traceResolvent_le_inv_height hn x E η hη)) le_rfl)
  have hBound := norm_integral_le_good_bad (μ := μ) (measurableSet_bulkPointGood p law E₀ η₀ κ hη₀).compl
    (show 0 ≤ R+2*L from add_nonneg hR (by positivity)) hgood hAll
  rw [hIeq, Real.norm_eq_abs] at hBound
  exact hBound

end LevyProbe
