module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! The inverse-density approximation for neighboring classical locations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- `universalityperturbation2`: if the density is bounded below along a
quantile interval, the first-order spacing is its cumulative mass increment
divided by the density at the initial quantile. The remainder is quadratic
in the mass increment. Both orientations of the interval are included. -/
theorem abs_spacing_sub_mass_div_density_le {f : ℝ → ℝ} (hf : Continuous f)
    {u v c L m : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hFloor : ∀ x ∈ uIcc u v, c ≤ f x)
    (hLip : ∀ x ∈ uIcc u v, |f x-f u| ≤ L*|x-u|)
    (hMass : (∫ x in u..v, f x) = m) :
    |v-u-m/f u| ≤ (L/c^3)*m^2 := by
  have hfu : 0 < f u := hc.trans_le (hFloor u left_mem_uIcc)
  have floorIntegral {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, c ≤ f x) :
      c*(b-a) ≤ ∫ x in a..b, f x := by
    have hInt := intervalIntegral.integral_mono_on (μ := volume) hab (continuous_const.intervalIntegrable a b)
      (hf.intervalIntegrable a b) h
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm c] using hInt
  have hDist : c*|v-u| ≤ |m| := by
    rw [← hMass]
    rcases le_or_gt u v with huv | hvu
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      exact (floorIntegral huv (by simpa only [uIcc_of_le huv] using hFloor)).trans (le_abs_self _)
    · rw [intervalIntegral.integral_symm v u, abs_neg, abs_sub_comm v u,
        abs_of_nonneg (sub_nonneg.mpr hvu.le)]
      exact (floorIntegral hvu.le (by simpa only [uIcc_comm u v, uIcc_of_le hvu.le] using hFloor)).trans
        (le_abs_self _)
  have hShort : |v-u| ≤ |m|/c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using hDist)
  have hIntErr : |m-f u*(v-u)| ≤ L*|v-u|^2 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
      (f := fun x => f x-f u) (C := L*|v-u|) (fun x hx => by
        rw [Real.norm_eq_abs]
        exact (hLip x (uIoc_subset_uIcc hx)).trans
          (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx)) hL))
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable u v) (continuous_const.intervalIntegrable u v),
      hMass, intervalIntegral.integral_const, smul_eq_mul, mul_comm (v-u), Real.norm_eq_abs,
      mul_assoc, ← pow_two] at hb
    exact hb
  have hSame : v-u-m/f u = (f u*(v-u)-m)/f u := by
    field_simp [hfu.ne']
  calc
    _ = |m-f u*(v-u)|/f u := by rw [hSame, abs_div, abs_of_pos hfu, abs_sub_comm]
    _ ≤ L*|v-u|^2/f u := div_le_div_of_nonneg_right hIntErr hfu.le
    _ ≤ L*(|m|/c)^2/c := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hShort 2) hL) hfu.le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) hc (hFloor u left_mem_uIcc)
    _ = (L/c^3)*m^2 := by
      rw [div_pow, sq_abs]
      field_simp [hc.ne']

end LevyProbe
