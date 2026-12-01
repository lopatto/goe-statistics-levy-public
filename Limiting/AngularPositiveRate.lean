module

public import Limiting.RadialMomentPath
import Mathlib.Analysis.Complex.RealDeriv

/-! Extend smooth positive segment rates without changing their values or derivatives on the segment. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

theorem hasDerivAt_sq_positivePart (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    simp [max_eq_left (mem_Iio.mp ht).le]
  · have hl : HasDerivWithinAt (fun t : ℝ => (max 0 t) ^ 2) 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ (by simp)
      intro t ht
      simp [max_eq_left (mem_Iic.mp ht)]
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hr : HasDerivWithinAt (fun t : ℝ => (max 0 t) ^ 2) 0 (Ici 0) 0 := by
      refine hsq.hasDerivWithinAt.congr ?_ (by simp)
      intro t ht
      rw [max_eq_right (mem_Ici.mp ht)]
    have h := hl.union hr
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    simpa using h
  · rw [max_eq_right h.le]
    have hD : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [max_eq_right (mem_Ioi.mp ht).le]

/-- A smooth correction enforces positive damping and vanishes at rates already above a. -/
def angularPositiveRate (a : ℝ) (w : ℂ) : ℂ :=
  w + (((max 0 (a - w.re)) ^ 2 / a : ℝ) : ℂ)

theorem angularPositiveRate_eq {a : ℝ} {w : ℂ} (hw : a ≤ w.re) : angularPositiveRate a w = w := by
  simp [angularPositiveRate, max_eq_left (sub_nonpos.mpr hw)]

theorem angularPositiveRate_re_le {a : ℝ} (ha : 0 < a) (w : ℂ) :
    3 * a / 4 ≤ (angularPositiveRate a w).re := by
  by_cases hw : a ≤ w.re
  · rw [angularPositiveRate_eq hw]
    linarith
  unfold angularPositiveRate
  rw [Complex.add_re, Complex.ofReal_re, max_eq_right (sub_nonneg.mpr (le_of_not_ge hw))]
  have h : (3 * a / 4 - w.re) * a ≤ (a - w.re) ^ 2 := by nlinarith [sq_nonneg (w.re - a / 2)]
  have h' := (le_div_iff₀ ha).mpr h
  linarith

def angularPositiveRateDerivative (a : ℝ) (w d : ℂ) : ℂ :=
  d + (((2 * max 0 (a - w.re) * (-d.re)) / a : ℝ) : ℂ)

theorem angularPositiveRateDerivative_eq {a : ℝ} {w d : ℂ} (hw : a ≤ w.re) :
    angularPositiveRateDerivative a w d = d := by
  simp [angularPositiveRateDerivative, max_eq_left (sub_nonpos.mpr hw)]

theorem hasDerivAt_angularPositiveRate {a x : ℝ} {H : ℝ → ℂ} {d : ℂ} (hH : HasDerivAt H d x) :
    HasDerivAt (fun y => angularPositiveRate a (H y)) (angularPositiveRateDerivative a (H x) d) x := by
  have hRe : HasDerivAt (fun y => (H y).re) d.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hH
  have h := (hasDerivAt_sq_positivePart (a - (H x).re)).comp x (hRe.const_sub a)
  have h' := hH.add (h.div_const a).ofReal_comp
  change HasDerivAt (H + fun y => (((max 0 (a - (H y).re)) ^ 2 / a : ℝ) : ℂ))
    (angularPositiveRateDerivative a (H x) d) x
  simpa only [angularPositiveRateDerivative, Function.comp_apply] using h'

theorem continuous_angularPositiveRateDerivative {a : ℝ} {H d : ℝ → ℂ}
    (hH : Continuous H) (hd : Continuous d) :
    Continuous (fun x => angularPositiveRateDerivative a (H x) (d x)) := by
  unfold angularPositiveRateDerivative
  fun_prop

end LevyProbe
