module

public import Gaussian.ShiftHelfferRectangleSplit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Reflection reduces the two nonreal Helffer–Sjöstrand rectangles to
the single positive-height rectangle while keeping the small strip. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate Interval

namespace LevyProbe

/-- Exact change of height and conjugation of the nested interval integral. -/
theorem integral_interval_lower_eq_conj_upper_of_reflect
    {F : ℝ × ℝ → ℂ} {a b r H : ℝ} (hab : a ≤ b) (hr : 0 < r) (hrH : r ≤ H)
    (hRef : ∀ x y : ℝ, 0 < y → F (x,-y) = conj (F (x,y))) :
    (∫ y in (-H)..(-r), ∫ x in a..b, F (x,y)) =
      conj (∫ y in r..H, ∫ x in a..b, F (x,y)) := by
  let J (y : ℝ) := ∫ x in a..b, F (x,y)
  have hJ (y : ℝ) (hy : y ∈ [[r,H]]) : J (-y) = conj (J y) := by
    have hy₀ : 0 < y := hr.trans_le ((uIcc_of_le hrH ▸ hy) : y ∈ Icc r H).1
    calc
      _ = ∫ x in a..b, conj (F (x,y)) := intervalIntegral.integral_congr (fun x _ => hRef x y hy₀)
      _ = _ := by simp only [J,intervalIntegral.integral_of_le hab,integral_conj]
  change (∫ y in (-H)..(-r), J y) = _
  rw [← intervalIntegral.integral_comp_neg (f := J) (a := r) (b := H)]
  refine (intervalIntegral.integral_congr hJ).trans ?_
  simp only [J,intervalIntegral.integral_of_le hrH,integral_conj]

/-- The whole-plane norm costs the small strip and twice the positive
nonreal contribution for an integrable reflected kernel. -/
theorem norm_integral_le_smallStrip_add_two_upper_of_reflect
    {F : ℝ × ℝ → ℂ} (hF : Integrable F) {a b r H : ℝ}
    (hab : a ≤ b) (hr : 0 < r) (hrH : r ≤ H)
    (hFx : ∀ p : ℝ × ℝ, p.1 ∉ Icc a b → F p = 0)
    (hFy : ∀ p : ℝ × ℝ, p.2 ∉ Icc (-H) H → F p = 0)
    (hRef : ∀ x y : ℝ, 0 < y → F (x,-y) = conj (F (x,y))) :
    ‖∫ p, F p‖ ≤ ‖∫ p in {p : ℝ × ℝ | |p.2| ≤ r}, F p‖ +
      2*‖∫ y in r..H, ∫ x in a..b, F (x,y)‖ := by
  rw [integral_eq_smallStrip_add_upper_lower hF hab hr.le hrH hFx hFy,
    integral_interval_lower_eq_conj_upper_of_reflect hab hr hrH hRef]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans_eq ?_)
  rw [Complex.norm_conj]
  ring

end LevyProbe
