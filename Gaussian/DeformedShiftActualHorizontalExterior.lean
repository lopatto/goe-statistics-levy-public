module

public import Gaussian.DeformedShiftHorizontalExteriorPower
public import Gaussian.DeformedShiftFullCovarianceHigh
public import Gaussian.LSYDeformedShiftCutoff
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform power decay of the actual unsolved spectral covariance outside the bulk strip. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff NNReal

namespace LevyProbe

private theorem measurable_shiftComplexWeightedTrace {n : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] {W : UpperEntries n → ℂ} (hW : Measurable W) :
    Measurable (shiftComplexWeightedTrace μ W) := by
  unfold shiftComplexWeightedTrace
  apply Finset.measurable_sum
  intro i _
  let g (p : ℂ × UpperEntries n) : ℂ :=
    W p.2 * (((eigenvalue p.2 i:ℝ):ℂ)-p.1)⁻¹^1
  have hEig : Measurable (fun p : ℂ × UpperEntries n => ((eigenvalue p.2 i:ℝ):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_eigenvalue i).comp measurable_snd)
  have hg : Measurable g :=
    (hW.comp measurable_snd).mul (((hEig.sub measurable_fst).inv).pow_const _)
  exact (hg.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

/-- The full spectral phase covariance is measurable in its complex
spectral parameter, including the real-axis values defined by the
Bochner integral. -/
theorem measurable_shiftComplexResolventCovariance {n : ℕ}
    (μ : Measure (UpperEntries n)) [IsFiniteMeasure μ]
    {W : UpperEntries n → ℂ} (hW : Measurable W) :
    Measurable (shiftComplexResolventCovariance μ W) :=
  (measurable_shiftComplexWeightedTrace μ hW).sub
    ((measurable_shiftComplexWeightedTrace μ measurable_const).const_mul (∫ w, W w ∂μ))

/-- The original horizontal exterior error uses the full, centered
covariance of the spectral phase. Its bound holds over both height signs
with no regularity or bulk inverse denominator imposed on the exterior. -/
theorem exists_deformedShift_actualHorizontalExteriorPower
    {A B : ℝ} (hA : 1 < A) (hB : 1 < B) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n →
      let N := (n:ℝ)
      let R := N^(A+B+3)
      ∀ {q cutoff : ℝ≥0} {r bulk ℓ : ℝ},
      0 < q → q ≤ 1 → q ≤ cutoff → (q:ℝ) ≤ r → 1 ≤ (ρ:ℝ)*R →
      0 < ℓ → 2*r < (ρ:ℝ)*bulk/4 →
      ∀ (u : UpperEntries n) {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ s : ℝ,
      let f := deformedShiftGrowingRawHeatProfileTest q ρ cutoff r R
      let μ := gaussianFrom u t
      let K := shiftComplexResolventCovariance μ (shiftSpectralPhase μ f s)
      let E := {x : ℝ | bulk/4 ≤ |x|} ×ˢ {y : ℝ | ℓ ≤ |y|}
      let F (xy : ℝ × ℝ) := Complex.I*(xy.2:ℂ)*Complex.ofReal (deriv (deriv f) xy.1)*
        (scaledShiftCutoff R xy.2:ℂ)*K ((xy.1:ℂ)+(xy.2:ℂ)*Complex.I)
      IntegrableOn F E ∧ ‖∫ xy in E, F xy‖ ≤ C*N^(-c) := by
  obtain ⟨c,C,hc,hC,hEstimate⟩ := exists_deformedShift_horizontalExteriorPower
    (p:=A+B+3) (by linarith only [hA,hB]) hρ
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn N R q cutoff r bulk ℓ hq hq₁ hqc hqr hRad hℓ hNear u t ht ht₁ s f μ K E F
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability _ _
  have hfc : Continuous f :=
    (contDiff_scaledShiftCutoff R).continuous.mul
      (continuous_goeShiftRawHeatProfileTest hq hρ (hq.trans_le hqc) r)
  let W := shiftSpectralPhase μ f s
  have hW : Measurable W := measurable_shiftSpectralPhase μ hfc.measurable s
  have hWb (w : UpperEntries n) : ‖W w‖ ≤ 1 := (norm_shiftSpectralPhase μ f s w).le
  have hK : Measurable K := measurable_shiftComplexResolventCovariance μ hW
  have him (x y : ℝ) : ((x:ℂ)+(y:ℂ)*Complex.I).im = y := by simp [Complex.mul_im]
  refine hEstimate hn hq hq₁ hqc hqr hRad hℓ hNear K hK ?_ ?_
  · intro x y hy
    have hz : ((x:ℂ)+(y:ℂ)*Complex.I).im ≠ 0 := by simpa only [him] using hy
    simpa only [him] using norm_shiftComplexResolventCovariance_le_inv_height hW hWb hz
  · intro x y hy
    have hN : 0 < N := Nat.cast_pos.mpr hn
    have hR : 0 < R := Real.rpow_pos_of_pos hN _
    have hnz := abs_pos.mp ((Real.sqrt_pos.mpr hR).trans_le hy)
    have hz : ((x:ℂ)+(y:ℂ)*Complex.I).im ≠ 0 := by simpa only [him] using hnz
    simpa only [him] using norm_deformedShift_fullCovariance_spectralPhase_le_inv_height_sq
      hn u ht ht₁ hfc.measurable s hz

end LevyProbe
