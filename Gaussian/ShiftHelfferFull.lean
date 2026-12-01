module

public import Gaussian.ShiftHelfferUpper
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The whole-plane scalar Helffer–Sjöstrand representation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff

namespace LevyProbe

private theorem deriv_neg_of_even {χ : ℝ → ℝ} (hχ : ∀ y, χ (-y) = χ y) (y : ℝ) :
    deriv χ (-y) = -deriv χ y := by
  have h := congrArg (fun f : ℝ → ℝ => deriv f y) (funext hχ)
  rw [deriv_comp_neg] at h
  exact (neg_eq_iff_eq_neg).mp h

private theorem helfferDbarTwice_resolvent_reflect {f χ : ℝ → ℝ}
    (hχ : ∀ y, χ (-y) = χ y) (a x y : ℝ) :
    helfferDbarTwice f χ x (-y) * helfferScalarResolvent a x (-y) =
      conj (helfferDbarTwice f χ x y * helfferScalarResolvent a x y) := by
  simp only [helfferDbarTwice, helfferScalarResolvent, hχ, deriv_neg_of_even hχ,
    Complex.ofReal_neg, map_mul, map_add, map_sub, map_inv₀, Complex.conj_ofReal, Complex.conj_I]
  rw [show (a : ℂ) - (x : ℂ) - -(y : ℂ) * Complex.I =
      (a : ℂ) - (x : ℂ) - (y : ℂ) * (-Complex.I) by ring]
  ring

/-- The full-plane scalar formula has coefficient \(1/(2\pi)\) when the
numerator is the doubled Wirtinger derivative used in LSY v4 (6.40). -/
theorem integral_helfferDbarTwice_resolvent
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    (hfs : HasCompactSupport f) (hχs : HasCompactSupport χ)
    {e₀ : ℝ} (he₀ : 0 < e₀) (hflat : ∀ y ∈ Ioo (-e₀) e₀, χ y = 1)
    (heven : ∀ y, χ (-y) = χ y) (a : ℝ) :
    (∫ p : ℝ × ℝ, helfferDbarTwice f χ p.1 p.2 * helfferScalarResolvent a p.1 p.2) =
      Complex.ofReal (2 * Real.pi * f a) := by
  let F (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2 * helfferScalarResolvent a p.1 p.2
  let S := (univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
  let J (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)
  have hS : MeasurableSet S := MeasurableSet.prod MeasurableSet.univ measurableSet_Ioi
  have hF : Integrable F :=
    integrable_helfferDbarTwice_mul_resolvent hf hχ hfs hχs he₀ hflat a
  have hJ : MeasurePreserving J volume volume := by
    simp only [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg _)
  have hReflect (p : ℝ × ℝ) : F (J p) = conj (F p) :=
    helfferDbarTwice_resolvent_reflect heven a p.1 p.2
  have hZero (p : ℝ × ℝ) (hp : p.2 = 0) : F p = 0 := by
    have hd : deriv χ 0 = 0 := deriv_helfferCutoff_eq_zero hflat (by simpa using he₀)
    simp [F, helfferDbarTwice, hp, hd]
  have hLower : (∫ p in Sᶜ, F p) = conj (∫ p in S, F p) := by
    rw [← integral_indicator hS.compl, ← integral_indicator hS, ← integral_conj]
    have hMap : (∫ p, Sᶜ.indicator F p) = ∫ p, Sᶜ.indicator F (J p) := by
      have hMeas : AEStronglyMeasurable (Sᶜ.indicator F)
          ((volume : Measure (ℝ × ℝ)).map J) := by
        rw [hJ.map_eq]
        exact hF.aestronglyMeasurable.indicator hS.compl
      simpa only [hJ.map_eq] using integral_map hJ.measurable.aemeasurable hMeas
    rw [hMap]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : 0 < p.2
    · have hP : p ∈ S := ⟨mem_univ _, hp⟩
      have hJp : J p ∈ Sᶜ := by
        change ¬ (J p ∈ S)
        intro h
        have hbad : 0 < -p.2 := h.2
        linarith only [hp,hbad]
      rw [indicator_of_mem hJp, indicator_of_mem hP, hReflect]
    · have hP : p ∉ S := fun h => hp h.2
      rw [indicator_of_notMem hP, map_zero]
      by_cases hz : p.2 = 0
      · have hJp : J p ∈ Sᶜ := by
          change ¬ (J p ∈ S)
          intro h
          have hbad : 0 < -p.2 := h.2
          simpa [hz] using hbad
        rw [indicator_of_mem hJp, hZero (J p) (by simpa [J] using congrArg Neg.neg hz)]
      · have hN : p.2 < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
        have hJp : J p ∉ Sᶜ := not_not.mpr ⟨mem_univ _, neg_pos.mpr hN⟩
        rw [indicator_of_notMem hJp]
  have hUpper : (∫ p in S, F p).re = Real.pi * f a := by
    rw [← show (∫ p in S, (F p).re) = (∫ p in S, F p).re from integral_re hF.integrableOn]
    exact integral_helfferDbarTwice_resolvent_upper hf hχ hfs hχs he₀ hflat a
  change (∫ p, F p) = _
  rw [← integral_add_compl hS hF, hLower]
  apply Complex.ext
  · rw [Complex.add_re, Complex.conj_re, hUpper, Complex.ofReal_re]
    ring
  · simp only [Complex.add_im, Complex.conj_im, add_neg_cancel, Complex.ofReal_im]

end LevyProbe
