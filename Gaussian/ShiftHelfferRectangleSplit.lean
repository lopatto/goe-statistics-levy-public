module

public import Mathlib.MeasureTheory.Integral.Prod

/-! Splitting the actual plane integral at the two artificial heights. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

private theorem setIntegral_Icc_prod_Icc_eq_intervalIntegral {F : ℝ × ℝ → ℂ}
    (hF : Integrable F) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ p in Icc a b ×ˢ Icc c d, F p) = ∫ y in c..d, ∫ x in a..b, F (x,y) := by
  have hI : IntegrableOn F (Icc a b ×ˢ Icc c d) := hF.integrableOn
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hI
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_symm F hI,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hcd]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- The two outer rectangles and the real-axis strip recover the full
Helffer–Sjöstrand integral when its weighted integrand has compact support. -/
theorem integral_eq_smallStrip_add_upper_lower {F : ℝ × ℝ → ℂ}
    (hF : Integrable F) {a b r H : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) (hrH : r ≤ H)
    (hFx : ∀ p : ℝ × ℝ, p.1 ∉ Icc a b → F p = 0)
    (hFy : ∀ p : ℝ × ℝ, p.2 ∉ Icc (-H) H → F p = 0) :
    (∫ p, F p) = (∫ p in {p : ℝ × ℝ | |p.2| ≤ r}, F p) +
      (∫ y in r..H, ∫ x in a..b, F (x,y)) +
      (∫ y in (-H)..(-r), ∫ x in a..b, F (x,y)) := by
  let S : Set (ℝ × ℝ) := {p | |p.2| ≤ r}
  let J (y : ℝ) := ∫ x in a..b, F (x,y)
  have hJ : Integrable J := by
    have hI : IntegrableOn F (Icc a b ×ˢ (univ : Set ℝ)) := hF.integrableOn
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ] at hI
    unfold J
    simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact hI.integral_prod_right
  have hH : 0 ≤ H := hr.trans hrH
  have hhr : -H ≤ -r := neg_le_neg hrH
  have hrr : -r ≤ r := (neg_nonpos.mpr hr).trans hr
  have hHH : -H ≤ H := (neg_nonpos.mpr hH).trans hH
  have hFull : (∫ p, F p) = ∫ y in (-H)..H, J y := by
    rw [← setIntegral_Icc_prod_Icc_eq_intervalIntegral hF hab hHH]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    by_cases hx : p.1 ∈ Icc a b
    · exact hFy p (fun hy => hp ⟨hx, hy⟩)
    · exact hFx p hx
  have hSmall : (∫ p in S, F p) = ∫ y in (-r)..r, J y := by
    have hs : MeasurableSet S :=
      measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const
    rw [← setIntegral_Icc_prod_Icc_eq_intervalIntegral hF hab hrr]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs
    · exact fun _ hp => abs_le.mpr hp.2
    · rintro p ⟨hp, hx⟩
      exact hFx p (fun hx' => hx ⟨hx', abs_le.mp hp⟩)
  change (∫ p, F p) = (∫ p in S, F p) + (∫ y in r..H, J y) + (∫ y in (-H)..(-r), J y)
  rw [hFull, hSmall]
  have hFirst := intervalIntegral.integral_add_adjacent_intervals
    (a := -H) (b := -r) (c := r) hJ.intervalIntegrable hJ.intervalIntegrable
  have hSecond := intervalIntegral.integral_add_adjacent_intervals
    (a := -H) (b := r) (c := H) hJ.intervalIntegrable hJ.intervalIntegrable
  rw [← hSecond, ← hFirst]
  abel

end LevyProbe
