module

public import Gaussian.DeformedShiftHighCavityMoment
public import Gaussian.DeformedShiftHighDenominator
public import Gaussian.DeformedShiftSchurReferenceMoments
public import Gaussian.DeformedShiftDeletionVariance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The same deletion ratio gives (6.69) for the actual law on the
unrestricted high-height strip.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

private theorem eventually_log_pow_eight_le_nat :
    ∀ᶠ n : ℕ in atTop, (Real.log n)^8 ≤ (n : ℝ) := by
  have h := ((Real.isLittleO_pow_log_id_atTop (n := 8)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (by norm_num : 0 < (1 : ℝ))
  filter_upwards [h] with n hn
  simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (Real.log n)^8),
    abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n),one_mul,Function.comp_apply,id_eq] using hn

private theorem high_trace_norm_sq_drop_log {N a C L : ℝ} (hN : 0 < N)
    (ha : 0 < a) (hC : 0 ≤ C) (hL : L ≤ N) (p : ℕ) :
    C*L/(N^2*a^p) ≤ C/(N*a^p) := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hC) ?_).trans_eq ?_
  · positivity
  · field_simp [hN.ne',ha.ne']

/-- The true high-height centered trace deletion has the Ward scale
`1/(N|η|^3)`, uniformly in all real energies and both signs. -/
theorem eventually_integral_norm_sq_centered_deformedShift_deletionTrace_le_of_large_height
    {h : ℝ} (hh : 0 < h) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n)
      (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0) (i : Fin n) (s : ℝ),
      0 < s → s ≤ min 1 (min h (h^2/4)) →
      ∀ z : ℂ, 2*h ≤ |z.im| →
        let μ := gaussianFrom u s
        let D (w : UpperEntries n) := (n : ℂ)*
          (traceResolvent w z.re z.im-normalizedMinorResolventTrace w i z.re z.im)
        (∫ w, ‖D w-(∫ v, D v ∂μ)‖^2 ∂μ) ≤ C/((n : ℝ)*|z.im|^3) := by
  obtain ⟨K,hK,hM⟩ := eventually_integral_norm_sq_minorTrace_sub_freeStieltjesComplex_le_of_large_height hh
  obtain ⟨J,hJ,hS⟩ := eventually_integral_norm_sq_minorSquare_sub_freeDeriv_le_of_large_height hh
  let Q := 8*Real.exp 1*(200000:ℝ)^2
  let C₁ := 3*(K/h^2+2+Q/h^2)
  let C₂ := 4+2*J
  let C := 2*C₂/h^3+8*C₁/h
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hM,hS,eventually_log_pow_eight_le_nat] with n hM hS hLog
  intro u hu i s hs hsH z hz μ D
  let a := |z.im|
  have hn := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have haH : h ≤ a := (by linarith only [hh] : h ≤ 2*h).trans hz
  have ha := hh.trans_le haH
  have hz₀ := abs_pos.mp ha
  have hs₁ : s ≤ 1 := hsH.trans (min_le_left _ _)
  have hs₂ : s^2 ≤ 1 := pow_le_one₀ hs.le hs₁
  have hsA : s ≤ h^2/4 := hsH.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTr := (hM u hu i s hs hsH z haH).trans (high_trace_norm_sq_drop_log hN ha hK.le hLog 2)
  have hDer := (hS u hu i s hs hsH z hz).trans (high_trace_norm_sq_drop_log hN ha hJ.le hLog 4)
  let X (w : UpperEntries n) := |(normalizedMinorResolventTrace w i z.re z.im).im|
  let _ : IsProbabilityMeasure μ := by
    rw [show μ = gaussianFrom u s from rfl,← map_gaussianFromStandardUpper]
    infer_instance
  have hX : (∫ w, X w ∂μ) ≤ a⁻¹ := by
    refine (integral_mono (integrable_abs_im_normalizedMinorResolventTrace u i s hz₀)
      (integrable_const (a⁻¹ : ℝ)) (fun w => ?_)).trans_eq ?_
    · exact (Complex.abs_im_le_norm _).trans (norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz₀)
    · rw [integral_const,probReal_univ,one_smul]
  have hAvar := integral_norm_sq_centered_deformedShiftSchurDenominator_le_of_reference u hu i hs.le hz₀
    (deformedFreeStieltjesComplex u s z)
  have hBvar := integral_norm_sq_deformedShiftSchurTraceResponse_sub_freeDeriv_le_of_reference u hu i hs hz₀
  dsimp only at hAvar hBvar
  have hA₂ : 0 < a^2 := sq_pos_of_pos ha
  have hAden : (n : ℝ)*h^2 ≤ (n : ℝ)*a^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le haH 2) hN.le
  have hQ₂ := integral_norm_sq_gaussianSchurFluctuation_le_of_height u hu i hs.le hz₀
  dsimp only at hQ₂
  have hAvar' : _ ≤ C₁/(n : ℝ) := hAvar.trans (by
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hTr (sq_nonneg s))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs₁ (by norm_num)) hN.le)) hQ₂)
      (by norm_num : 0 ≤ (3 : ℝ))).trans ?_
    have h₁ : s^2*(K/((n : ℝ)*a^2)) ≤ K/((n : ℝ)*h^2) := by
      calc
        _ ≤ 1*(K/((n : ℝ)*a^2)) := mul_le_mul_of_nonneg_right hs₂ (by positivity)
        _ ≤ _ := by rw [one_mul]; exact div_le_div_of_nonneg_left hK.le (by positivity) hAden
    have h₂ : Q*s^2/((n : ℝ)*a^2) ≤ Q/((n : ℝ)*h^2) := by
      calc
        _ ≤ Q/((n : ℝ)*a^2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hs₂ hQ
        _ ≤ _ := div_le_div_of_nonneg_left hQ (by positivity) hAden
    change 3*(s^2*(K/((n : ℝ)*a^2))+2*1/(n : ℝ)+Q*s^2/((n : ℝ)*a^2)) ≤ _
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ le_rfl) h₂) (by norm_num)).trans_eq
      (by unfold C₁; ring))
  have hBvar' : _ ≤ C₂/((n : ℝ)*a^4) := hBvar.trans (by
    refine (add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
      (mul_le_mul_of_nonneg_left hDer (by positivity))).trans ?_
    have hScale : (4*s^2/((n : ℝ)*a^3))*a⁻¹ = (4*s^2)/((n : ℝ)*a^4) := by ring
    rw [hScale]
    have h₁ : 4*s^2/((n : ℝ)*a^4) ≤ 4/((n : ℝ)*a^4) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs₂ (by norm_num : 0 ≤ (4 : ℝ))
    have h₂ : 2*s^2*(J/((n : ℝ)*a^4)) ≤ 2*(J/((n : ℝ)*a^4)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs₂ (by norm_num : 0 ≤ (2 : ℝ))
    exact (add_le_add h₁ h₂).trans_eq (by unfold C₂; ring))
  have hSt : ‖1+(s : ℂ)*deriv (deformedFreeStieltjesComplex u s) z‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_of_nonneg hs.le]
    have hB := norm_deriv_deformedFreeStieltjesComplex_le hn u hs hz₀
    have hClose : s*(4/a^2) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one hA₂]
      have h := (mul_le_mul_of_nonneg_left hsA (by norm_num : 0 ≤ (4:ℝ))).trans
        (show 4*(h^2/4) ≤ a^2 by
          rw [show 4*(h^2/4)=h^2 by ring]
          exact pow_le_pow_left₀ hh.le haH 2)
      nlinarith only [h]
    have hPart : s*‖deriv (deformedFreeStieltjesComplex u s) z‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hB hs.le).trans hClose
    linarith only [hPart]
  have hRatio := integral_norm_sq_centered_deformedShift_deletionTrace_le_of_entry_moments
    u hu i hs hz₀ (H := univ) MeasurableSet.univ (L := a) (C := 2) ha (by norm_num)
    hSt (abs_height_le_norm_integral_deformedShiftSchurDenominator u hu i hs.le hz₀)
    (fun w _ => abs_height_le_norm_deformedShiftSchurDenominator w i z.re hz₀) hAvar' hBvar'
  dsimp only at hRatio
  simp only [compl_univ,measureReal_empty,mul_zero,add_zero] at hRatio
  refine hRatio.trans ?_
  have ha₃ := pow_le_pow_left₀ hh.le haH 3
  calc
    _ = (2*C₂/a^3+8*C₁/a)/((n : ℝ)*a^3) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hh 3) ha₃)
      (div_le_div_of_nonneg_left (by positivity) hh haH)) (by positivity)

end LevyProbe
