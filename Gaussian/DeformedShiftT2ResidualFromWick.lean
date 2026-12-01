module

public import Gaussian.DeformedShiftT2ReferenceWickArea
public import Gaussian.DeformedShiftVarianceContourCharacteristicResidual

/-! The exact Wick covariance returns to the full characteristic area residual. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- A complex scalar commutes with the two linear area integrals. -/
theorem deformedShiftVarianceContourAreaPair_const_mul (f g χ : ℝ → ℝ)
    (D D' : Set (ℝ×ℝ)) (K : ℂ → ℂ → ℂ) (a : ℂ) :
    deformedShiftVarianceContourAreaPair f g χ D D' (fun z q => a*K z q) =
      a*deformedShiftVarianceContourAreaPair f g χ D D' K := by
  unfold deformedShiftVarianceContourAreaPair
  let W (p q : ℝ×ℝ) := helfferDbarTwice f χ p.1 p.2*helfferDbarTwice g χ q.1 q.2*
    K ((p.1:ℂ)+(p.2:ℂ)*Complex.I) ((q.1:ℂ)+(q.2:ℂ)*Complex.I)
  calc
    _ = ∫ p in D, ∫ q in D', a*W p q := by
      apply integral_congr_ae
      refine ae_of_all _ fun p => integral_congr_ae (ae_of_all _ fun q => ?_)
      unfold W
      ring
    _ = _ := by simp_rw [integral_const_mul]; rfl

/-- The deterministic term subtracted in the full area residual is
exactly the retained free Wick integral with its original prefactor. -/
theorem deformedShiftCharacteristicAreaResidual_eq_sub_referenceWick
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) (f χ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    let μ := gaussianFrom u t
    let W := shiftSpectralPhase μ f s
    let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f)) s
    let S : Set (ℝ×ℝ) := {p | ε ≤ |p.2|}
    deformedShiftCharacteristicAreaResidual u t f χ ε s =
      (∫ p : ℝ×ℝ, helfferDbarTwice f χ p.1 p.2*shiftResolventCovariance μ W p.1 p.2) -
        (Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*
          deformedShiftVarianceContourAreaPair f f χ S S (fun z q => deformedShiftT2ReferenceWick u t z q ψ) := by
  intro μ W ψ S
  unfold deformedShiftCharacteristicAreaResidual
  let a := Complex.I*(s:ℂ)/(2*(Real.pi:ℂ))
  let K (z q : ℂ) := deformedShiftT2ReferenceWick u t z q ψ
  have h := deformedShiftT2ReferenceWick_retained_area_factor_eq hn u hu ht f f χ hε s ψ
  have hExact := (deformedShiftVarianceContourAreaPair_const_mul f f χ S S K a).symm.trans h
  change _ = _-a*deformedShiftVarianceContourAreaPair f f χ S S K
  rw [hExact]

/-- A stochastic comparison on central area domains and the error from
enlarging the filled physical area domain give a bound for the exact
residual in the characteristic differential equation. -/
theorem norm_deformedShiftCharacteristicAreaResidual_le_of_referenceWick
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {f χ : ℝ → ℝ} (hf : Measurable f) (ε s : ℝ)
    {D D' : Set (ℝ×ℝ)} (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (hLeft : ∀ p ∈ D, p.2 ≠ 0) (hRight : ∀ q ∈ D', q.2 ≠ 0) {R E : ℝ} :
    let μ := gaussianFrom u t
    let W := shiftSpectralPhase μ f s
    let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f)) s
    let S : Set (ℝ×ℝ) := {p | ε ≤ |p.2|}
    let A := deformedShiftVarianceContourActual u t
    ‖(∫ p : ℝ×ℝ, helfferDbarTwice f χ p.1 p.2*shiftResolventCovariance μ W p.1 p.2) -
      (Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*
        deformedShiftVarianceContourAreaPair f f χ D D' (fun z q => deformedShiftT2ReferenceWick u t z q ψ)‖ ≤ R →
    ‖deformedShiftVarianceContourAreaPair f f χ D D' A-
      deformedShiftVarianceContourAreaPair f f χ S S A‖ ≤ E →
    ‖deformedShiftCharacteristicAreaResidual u t f χ ε s‖ ≤ R+(|s|/Real.pi)*E := by
  intro μ W ψ S A hStoch hArea
  let J := ∫ p : ℝ×ℝ, helfferDbarTwice f χ p.1 p.2*shiftResolventCovariance μ W p.1 p.2
  let core := deformedShiftVarianceContourAreaPair f f χ D D' A
  let full := deformedShiftVarianceContourAreaPair f f χ S S A
  let c := (Complex.I*(s:ℂ)/(Real.pi:ℂ))*ψ
  have h := deformedShiftT2ReferenceWick_area_factor_eq hn u hu ht f f χ s ψ hD hD' hLeft hRight
  rw [deformedShiftVarianceContourAreaPair_const_mul] at h
  rw [h] at hStoch
  have hStoch' : ‖J-c*core‖ ≤ R := hStoch
  have hArea' : ‖core-full‖ ≤ E := hArea
  have hE : 0 ≤ E := (norm_nonneg _).trans hArea'
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability _ _
  have hm : Measurable (centeredShiftSpectralStatistic μ f) := by
    unfold centeredShiftSpectralStatistic
    exact (measurable_shiftSpectralStatistic hf).sub_const _
  let _ : IsProbabilityMeasure (μ.map (centeredShiftSpectralStatistic μ f)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hψ : ‖ψ‖ ≤ 1 := norm_charFun_le_one s
  have hFactor : ‖c‖ ≤ |s|/Real.pi := by
    unfold c
    rw [norm_mul,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,Complex.norm_real,
      one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hψ (by positivity : 0 ≤ |s|/Real.pi)
  change ‖J-c*full‖ ≤ _
  rw [show J-c*full = (J-c*core)+c*(core-full) by ring]
  refine (norm_add_le _ _).trans (add_le_add hStoch' ?_)
  rw [norm_mul]
  exact mul_le_mul hFactor hArea' (norm_nonneg _) (by positivity)

end LevyProbe
