module

public import Gaussian.DeformedShiftT2ReferenceWick
public import Gaussian.DeformedShiftVarianceContourArea
public import Gaussian.ShiftSpectralPairDiagonal

/-! The integrated free Wick expression is the actual filled contour covariance. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The reference Wick expression and the filled physical kernel give
the same two-area pairing with the original scalar coefficient. The
two spectral variables are distinct almost everywhere in the inner
Lebesgue integral, independently of the shapes of the retained sets. -/
theorem deformedShiftT2ReferenceWick_area_factor_eq
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) (f g χ : ℝ → ℝ) (s : ℝ) (ψ : ℂ)
    {D D' : Set (ℝ×ℝ)} (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (hLeft : ∀ p ∈ D, p.2 ≠ 0) (hRight : ∀ q ∈ D', q.2 ≠ 0) :
    deformedShiftVarianceContourAreaPair f g χ D D'
      (fun z q => (Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*deformedShiftT2ReferenceWick u t z q ψ) =
      ((Complex.I*(s:ℂ)/(Real.pi:ℂ))*ψ)*
        deformedShiftVarianceContourAreaPair f g χ D D' (deformedShiftVarianceContourActual u t) := by
  let c := (Complex.I*(s:ℂ)/(Real.pi:ℂ))*ψ
  let chart (p : ℝ×ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hIm (p : ℝ×ℝ) : (chart p).im = p.2 := by simp [chart,Complex.mul_im]
  calc
    _ = deformedShiftVarianceContourAreaPair f g χ D D'
        (fun z q => c*deformedShiftVarianceContourActual u t z q) := by
      unfold deformedShiftVarianceContourAreaPair
      apply setIntegral_congr_fun hD
      intro p hp
      apply integral_congr_ae
      filter_upwards [ae_shiftSpectralPair_ne_fixed_of_restrict (chart p) D',ae_restrict_mem hD']
        with q hneq hq
      have hz : (chart p).im ≠ 0 := by rw [hIm]; exact hLeft p hp
      have hw : (chart q).im ≠ 0 := by rw [hIm]; exact hRight q hq
      have hWick := deformedShiftT2ReferenceWick_contour_factor_eq hn u hu ht hz hw hneq s ψ
      rw [← deformedShiftVarianceContourActual_eq_deriv hn u ht hz hw] at hWick
      change helfferDbarTwice f χ p.1 p.2*helfferDbarTwice g χ q.1 q.2*
          ((Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*deformedShiftT2ReferenceWick u t (chart p) (chart q) ψ) =
        helfferDbarTwice f χ p.1 p.2*helfferDbarTwice g χ q.1 q.2*
          (c*deformedShiftVarianceContourActual u t (chart p) (chart q))
      rw [hWick]
    _ = _ := by
      unfold deformedShiftVarianceContourAreaPair
      have hF (p q : ℝ×ℝ) :
          helfferDbarTwice f χ p.1 p.2*helfferDbarTwice g χ q.1 q.2*
            (c*deformedShiftVarianceContourActual u t (chart p) (chart q)) =
          c*(helfferDbarTwice f χ p.1 p.2*helfferDbarTwice g χ q.1 q.2*
            deformedShiftVarianceContourActual u t (chart p) (chart q)) := by ring
      let W (p q : ℝ×ℝ) := helfferDbarTwice f χ p.1 p.2*helfferDbarTwice g χ q.1 q.2*
        deformedShiftVarianceContourActual u t (chart p) (chart q)
      change (∫ p in D, ∫ q in D', helfferDbarTwice f χ p.1 p.2*helfferDbarTwice g χ q.1 q.2*
          (c*deformedShiftVarianceContourActual u t (chart p) (chart q))) =
        c*(∫ p in D, ∫ q in D', W p q)
      calc
        _ = ∫ p in D, ∫ q in D', c*W p q := by
          apply integral_congr_ae
          exact ae_of_all _ fun p => integral_congr_ae (ae_of_all _ (hF p))
        _ = _ := by simp_rw [integral_const_mul]

/-- Specialization to both signs of the full retained area appearing in
the deformed characteristic differential equation. -/
theorem deformedShiftT2ReferenceWick_retained_area_factor_eq
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) (f g χ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) (ψ : ℂ) :
    let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
    deformedShiftVarianceContourAreaPair f g χ S S
      (fun z q => (Complex.I*(s:ℂ)/(2*(Real.pi:ℂ)))*deformedShiftT2ReferenceWick u t z q ψ) =
      ((Complex.I*(s:ℂ)/(Real.pi:ℂ))*ψ)*
        deformedShiftVarianceContourAreaPair f g χ S S (deformedShiftVarianceContourActual u t) := by
  intro S
  have hS : MeasurableSet S := measurableSet_le measurable_const (continuous_abs.comp continuous_snd).measurable
  have hNonreal (p : ℝ×ℝ) (hp : p ∈ S) : p.2 ≠ 0 := abs_pos.mp (hε.trans_le hp)
  exact deformedShiftT2ReferenceWick_area_factor_eq hn u hu ht f g χ s ψ hS hS hNonreal hNonreal

end LevyProbe
