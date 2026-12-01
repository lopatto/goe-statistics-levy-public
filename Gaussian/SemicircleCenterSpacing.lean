module

public import Gaussian.NativeQuantileCumulatives
public import Gaussian.QuantileSpacing
import Gaussian.GOEMinor
import Gaussian.OscillatorSemicircle

/-! Centered energy comparison for an approximate semicircle classical rank. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace LevyProbe

/-- Reflection and the total semicircle mass give the exact center rank. -/
theorem semicircleCumulativeMass_zero : semicircleCumulativeMass 0 = 1/2 := by
  have hDensity : semicircleDensity = fun x => (1/2:ℝ)*oscillatorSemicircleDensity 2 x := by
    funext x
    have hSqrt : Real.sqrt (max (4-x^2) 0) = Real.sqrt (4-x^2) := by
      rcases le_total 0 (4-x^2) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]
    unfold semicircleDensity oscillatorSemicircleDensity
    norm_num
    rw [hSqrt]
    ring
  unfold semicircleCumulativeMass
  rw [hDensity, integral_const_mul, integral_Iic_zero_oscillatorSemicircleDensity 2 (by norm_num)]
  norm_num

theorem semicircleCumulativeMass_sub_eq_intervalIntegral (a b : ℝ) :
    semicircleCumulativeMass b-semicircleCumulativeMass a = ∫ x in a..b, semicircleDensity x := by
  rw [← intervalIntegral.integral_Iic_sub_Iic integrable_semicircleDensity_native.integrableOn
    integrable_semicircleDensity_native.integrableOn]
  rfl

private theorem sq_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x^2 ≤ 1 := by
  rw [← sq_abs x]
  simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2

theorem semicircleDensity_lower_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    1/(2*Real.pi) ≤ semicircleDensity x := by
  have h := sq_le_one_of_abs_le_one hx
  unfold semicircleDensity
  rw [max_eq_left (by linarith only [h] : 0 ≤ 4-x^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith only [h] : 1 ≤ 4-x^2)

/-- At the center the semicircle profile has a uniform first-order envelope. -/
theorem abs_semicircleDensity_sub_zero_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    |semicircleDensity x-semicircleDensity 0| ≤ (1/(2*Real.pi))*|x| := by
  let a := Real.sqrt (4-x^2)
  have hs := sq_le_one_of_abs_le_one hx
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hCore : 0 ≤ 4-x^2 := by linarith only [hs]
  have ha₂ : a ≤ 2 := by
    have h := Real.sqrt_le_sqrt (sub_le_self (4 : ℝ) (sq_nonneg x))
    have hFour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [hFour] using h
  have hAbs : 2-a ≤ |x| := by
    have hProduct : (2-a)*(2+a) = x^2 := by
      have he := Real.sq_sqrt hCore
      change a^2 = _ at he
      nlinarith only [he]
    calc
      _ ≤ (2-a)*(2+a) := le_mul_of_one_le_right (sub_nonneg.mpr ha₂) (by linarith only [ha])
      _ = x^2 := hProduct
      _ ≤ _ := by rw [← sq_abs x,pow_two]; exact mul_le_of_le_one_right (abs_nonneg x) hx
  have hFormula : semicircleDensity x-semicircleDensity 0 = (a-2)/(2*Real.pi) := by
    rw [semicircleDensity_zero, semicircleDensity, max_eq_left hCore]
    change a/(2*Real.pi)-1/Real.pi = _
    ring
  rw [hFormula, abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi), abs_of_nonpos (sub_nonpos.mpr ha₂),
    neg_sub, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hAbs (by positivity)

private theorem semicircleCumulativeMass_segment_lower {u v : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) (huv : u ≤ v) :
    (1/(2*Real.pi))*(v-u) ≤ semicircleCumulativeMass v-semicircleCumulativeMass u := by
  rw [semicircleCumulativeMass_sub_eq_intervalIntegral]
  have h := intervalIntegral.integral_mono_on (μ := volume) huv
    (continuous_const.intervalIntegrable u v) (continuous_semicircleDensity_native.intervalIntegrable u v)
      (fun q (hq : q ∈ Icc u v) => semicircleDensity_lower_of_abs_le_one
        (abs_le.mpr ⟨hu.1.trans hq.1,hq.2.trans hv.2⟩))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (v-u)] using h

/-- `universalityperturbation2`: a central approximately known semicircle
rank pins down the corresponding particle at the inverse-density grid,
with the measurement error plus a quadratic spacing remainder. -/
theorem exists_abs_sub_semicircleCenterGrid_le_of_rank_error :
    ∃ C > 0, ∀ {x q e : ℝ}, 0 ≤ e → e ≤ 1 → e+|q| < 1/(2*Real.pi) →
      |semicircleCumulativeMass x-(1/2+q)| ≤ e →
      |x-q/semicircleDensity 0| ≤ C*(e+q^2) := by
  let c := 1/(2*Real.pi)
  let p := semicircleDensity 0
  have hc : 0 < c := by dsimp only [c]; positivity
  have hp : 0 < p := semicircleDensity_pos_of_abs_lt_two (by norm_num)
  let C := 2*(c/c^3)+p⁻¹
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro x q e he he₁ hSmall hClose
  let m := semicircleCumulativeMass x-1/2
  have hClose' : |m-q| ≤ e := by
    rw [show m-q = semicircleCumulativeMass x-(1/2+q) by dsimp only [m]; ring]
    exact hClose
  have hMass : |m| ≤ e+|q| := by
    have h := (abs_add_le (m-q) q).trans (add_le_add hClose' le_rfl)
    rwa [sub_add_cancel] at h
  have hCentral : |x| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · by_contra! h
      have hLeft := semicircleCumulativeMass_segment_lower (u := -1) (v := 0)
        (by norm_num) (by norm_num) (by norm_num)
      rw [semicircleCumulativeMass_zero] at hLeft
      have hMono := monotone_semicircleCumulativeMass h.le
      have hSmall' : |m| < c := hMass.trans_lt hSmall
      have hAbs := neg_le_abs m
      dsimp only [m] at hAbs
      change c*(0-(-1)) ≤ (1/2 : ℝ)-_ at hLeft
      linarith only [hLeft,hMono,hSmall',hAbs]
    · by_contra! h
      have hRight := semicircleCumulativeMass_segment_lower (u := 0) (v := 1)
        (by norm_num) (by norm_num) (by norm_num)
      rw [semicircleCumulativeMass_zero] at hRight
      have hMono := monotone_semicircleCumulativeMass h.le
      have hSmall' : |m| < c := hMass.trans_lt hSmall
      have hAbs := le_abs_self m
      dsimp only [m] at hAbs
      change c*(1-0) ≤ _-(1/2 : ℝ) at hRight
      linarith only [hRight,hMono,hSmall',hAbs]
  have hRegion : uIcc 0 x ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc (by norm_num) (abs_le.mp hCentral)
  have hM : (∫ y in 0..x, semicircleDensity y) = m := by
    rw [← semicircleCumulativeMass_sub_eq_intervalIntegral, semicircleCumulativeMass_zero]
  have hGrid := abs_spacing_sub_mass_div_density_le continuous_semicircleDensity_native hc hc.le
    (u := 0) (v := x) (fun z hz => semicircleDensity_lower_of_abs_le_one (abs_le.mpr (hRegion hz)))
    (fun z hz => by
      rw [sub_zero z]
      exact abs_semicircleDensity_sub_zero_le_of_abs_le_one (abs_le.mpr (hRegion hz))) hM
  have hMoment : m^2 ≤ 2*(e+q^2) := by
    rw [← sq_abs m]
    refine (pow_le_pow_left₀ (abs_nonneg _) hMass 2).trans ?_
    have heSq : e^2 ≤ e := by rw [pow_two]; exact mul_le_of_le_one_right he he₁
    nlinarith only [sq_abs q,sq_nonneg (e-|q|),heSq]
  have hCorr : |m/p-q/p| ≤ e/p := by
    rw [← sub_div, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hClose' hp.le
  change |x-q/p| ≤ C*(e+q^2)
  calc
    _ ≤ |x-m/p|+|m/p-q/p| := by
      rw [show x-q/p = (x-m/p)+(m/p-q/p) by ring]
      exact abs_add_le _ _
    _ ≤ (c/c^3)*m^2+e/p := add_le_add (by simpa only [sub_zero, p] using hGrid) hCorr
    _ ≤ (c/c^3)*(2*(e+q^2))+(e+q^2)/p :=
      add_le_add (mul_le_mul_of_nonneg_left hMoment (by positivity))
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg q)) hp.le)
    _ = _ := by dsimp only [C]; ring

end LevyProbe
