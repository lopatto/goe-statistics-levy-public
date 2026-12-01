module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Stable integration of the mesoscopic characteristic-function equation in LSY v4, (6.54)–(6.55). -/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped Interval

namespace LevyProbe

/-- `universalityperturbation2`: the Gaussian characteristic-function equation is stable
under a continuous forcing error. The integrating factor stays at most one on the integration
interval, so the characteristic approximation loses only the integral of the error. -/
theorem norm_shiftCharacteristic_sub_gaussian_le_of_ode {ψ err : ℝ → ℂ}
    {v T : ℝ} (hv : 0 ≤ v) (hT : 0 ≤ T) (hψ₀ : ψ 0 = 1) (hErr : ContinuousOn err (Icc 0 T))
    (hODE : ∀ x ∈ Icc 0 T, HasDerivAt ψ ((-v * x) • ψ x + err x) x) :
    ‖ψ T - (Real.exp (-(v * T^2 / 2)) : ℂ)‖ ≤ ∫ x in 0..T, ‖err x‖ := by
  let a (x : ℝ) := v * (x ^ 2 - T ^ 2) / 2
  let W (x : ℝ) := Real.exp (a x)
  let Z (x : ℝ) := W x • ψ x
  have hA (x : ℝ) : HasDerivAt a (v * x) x := by
    have h := (((((hasDerivAt_id x).pow 2).sub_const (T^2)).const_mul v).div_const 2)
    convert h using 1
    · funext y
      simp only [a, Pi.pow_apply, id_eq]
    · simp only [id_eq, Nat.cast_ofNat]
      ring
  have hW (x : ℝ) : HasDerivAt W (W x * (v * x)) x := (hA x).exp
  have hZ (x : ℝ) (hx : x ∈ Icc 0 T) : HasDerivAt Z (W x • err x) x := by
    convert (hW x).smul (hODE x hx) using 1
    simp only [smul_add, smul_smul]
    rw [add_comm ((W x * (-v * x)) • ψ x) (W x • err x), add_assoc, ← add_smul,
      show W x * (-v * x) + W x * (v * x) = 0 by ring, zero_smul, add_zero]
  have hWC : Continuous W := by unfold W a; fun_prop
  have hZC : ContinuousOn (fun x => W x • err x) (Icc 0 T) := hWC.continuousOn.smul hErr
  have hZI : IntervalIntegrable (fun x => W x • err x) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hZC.integrableOn_Icc
  have hEI : IntervalIntegrable (fun x => ‖err x‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hErr.norm.integrableOn_Icc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hZ x (by simpa only [uIcc_of_le hT] using hx)) hZI
  have hZT : Z T = ψ T := by simp [Z, W, a]
  have hZ₀ : Z 0 = (Real.exp (-(v * T^2 / 2)) : ℂ) := by
    simp only [Z, W, a, zero_pow (by norm_num : 2 ≠ 0), zero_sub, hψ₀, Complex.real_smul, mul_one]
    congr 2
    ring
  rw [hZT, hZ₀] at hFTC
  rw [← hFTC]
  refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
  refine intervalIntegral.integral_mono_on hT hZI.norm hEI (fun x hx => ?_)
  have hAsq : x ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
  have hAneg : a x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr hAsq)) (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hAneg)

/-- `universalityperturbation2`: a uniform differential error gives the frequency times
the error as an explicit bound on the Gaussian approximation. -/
theorem norm_shiftCharacteristic_sub_gaussian_le_of_ode_uniform {ψ err : ℝ → ℂ}
    {v T ε : ℝ} (hv : 0 ≤ v) (hT : 0 ≤ T) (hψ₀ : ψ 0 = 1)
    (hErr : ContinuousOn err (Icc 0 T)) (hBound : ∀ x ∈ Icc 0 T, ‖err x‖ ≤ ε)
    (hODE : ∀ x ∈ Icc 0 T, HasDerivAt ψ ((-v * x) • ψ x + err x) x) :
    ‖ψ T - (Real.exp (-(v * T^2 / 2)) : ℂ)‖ ≤ T * ε := by
  refine (norm_shiftCharacteristic_sub_gaussian_le_of_ode hv hT hψ₀ hErr hODE).trans ?_
  have hEI : IntervalIntegrable (fun x => ‖err x‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hErr.norm.integrableOn_Icc
  calc
    _ ≤ ∫ _x : ℝ in 0..T, ε := intervalIntegral.integral_mono_on hT hEI (intervalIntegrable_const) hBound
    _ = _ := by simp [intervalIntegral.integral_const]

/-- `universalityperturbation2`: the same estimate holds at negative frequencies by
reflecting the differential equation on the interval from zero to the selected frequency. -/
theorem norm_shiftCharacteristic_sub_gaussian_le_of_ode_abs {ψ err : ℝ → ℂ}
    {v R ε : ℝ} (hv : 0 ≤ v) (hψ₀ : ψ 0 = 1)
    (hErr : ContinuousOn err (Icc (-R) R)) (hBound : ∀ x ∈ Icc (-R) R, ‖err x‖ ≤ ε)
    (hODE : ∀ x ∈ Icc (-R) R, HasDerivAt ψ ((-v * x) • ψ x + err x) x)
    {s : ℝ} (hs : |s| ≤ R) :
    ‖ψ s - (Real.exp (-(v * s^2 / 2)) : ℂ)‖ ≤ |s| * ε := by
  have hR : 0 ≤ R := (abs_nonneg s).trans hs
  by_cases hsign : 0 ≤ s
  · have hSub : Icc (0 : ℝ) s ⊆ Icc (-R) R := fun _ hx =>
      ⟨(neg_nonpos.mpr hR).trans hx.1, hx.2.trans (abs_le.mp hs).2⟩
    rw [abs_of_nonneg hsign]
    exact norm_shiftCharacteristic_sub_gaussian_le_of_ode_uniform hv hsign hψ₀ (hErr.mono hSub)
      (fun x hx => hBound _ (hSub hx)) (fun x hx => hODE _ (hSub hx))
  let ψr (x : ℝ) := ψ (-x)
  let er (x : ℝ) := -err (-x)
  have hs₀ : 0 ≤ -s := neg_nonneg.mpr (le_of_not_ge hsign)
  have hMap : MapsTo (fun x : ℝ => -x) (Icc 0 (-s)) (Icc (-R) R) := fun x hx =>
    ⟨by linarith [hx.2, (abs_le.mp hs).1], (neg_nonpos.mpr hx.1).trans hR⟩
  have hEC : ContinuousOn er (Icc 0 (-s)) := (hErr.comp continuous_neg.continuousOn hMap).neg
  have hB (x : ℝ) (hx : x ∈ Icc 0 (-s)) : ‖er x‖ ≤ ε := by
    simpa only [er, norm_neg] using hBound (-x) (hMap hx)
  have hDeriv (x : ℝ) (hx : x ∈ Icc 0 (-s)) :
      HasDerivAt ψr ((-v * x) • ψr x + er x) x := by
    have hn := ((hasDerivAt_id x).neg : HasDerivAt (fun x : ℝ => -x) (-1) x)
    convert (hODE (-x) (hMap hx)).scomp x hn using 1
    · rfl
    · simp only [ψr, er, neg_one_smul, neg_add_rev, ← neg_smul]
      rw [show -(-v * -x) = -v * x by ring, add_comm]
  have hψr₀ : ψr 0 = 1 := by simpa only [ψr, neg_zero] using hψ₀
  simpa only [ψr, neg_neg, neg_sq, abs_of_nonpos (le_of_not_ge hsign)] using
    (norm_shiftCharacteristic_sub_gaussian_le_of_ode_uniform hv hs₀ hψr₀ hEC hB hDeriv)

end LevyProbe
