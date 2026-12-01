module

public import Gaussian.DeformedShiftDenominatorThirdMoment
public import Gaussian.DeformedShiftMinorTraceAbsoluteMoment
public import Gaussian.DeformedShiftTraceSquareWard
import Gaussian.GOEConditioning

/-! The actual signed cubic keeps the native Ward scale under a bounded
minor tilt, including the true diagonal variance. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- A uniform upper bound on the signed cubic using only the measured
native local-law event and the free density upper bound. -/
theorem norm_integral_mul_cube_centered_deformedShiftSchurDenominator_le
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im)
    (T : UpperEntries n → ℂ) (hT : Measurable T) {C : ℝ} (hC : 0 ≤ C)
    (hTb : ∀ w, ‖T w‖ ≤ C) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hFree : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    {S : Set (UpperEntries n)} (hS : MeasurableSet S)
    (hLocal : ∀ w ∈ S, ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
      K/((n : ℝ)*|z.im|)) :
    let μ := gaussianFrom u t
    let a := |z.im|
    let p := μ.real Sᶜ
    let q := K/((n : ℝ)*a)
    let b := 2*q+(2/a)*p
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let W (w : UpperEntries n) := T (zeroSites w {i})
    ‖∫ w, W w*(A w-(∫ v, A v ∂μ))^3 ∂μ‖ ≤
      C*t^3*(b^3+(2/a)^3*p)+(6*C*t^2/(n : ℝ))*(b+(2/a)*p)+
        (6*C*t^3/((n : ℝ)*a))*(b*(M+q)+(2/a^2)*p)+
        (8*C*t^3/((n : ℝ)^2*a^2))*(M+q+a⁻¹*p) := by
  intro μ a p q b A W
  let m (w : UpperEntries n) := normalizedMinorResolventTrace w i z.re z.im
  let D (w : UpperEntries n) := m w-(∫ v, m v ∂μ)
  let X (w : UpperEntries n) := (t : ℂ)*D w
  let U (w : UpperEntries n) := ‖D w‖
  let J (w : UpperEntries n) := |(m w).im|
  let G (w : UpperEntries n) := minorResolvent w i z.re z.im
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have ha : 0 < a := abs_pos.mpr hz.ne'
  have hm : Measurable m := measurable_normalizedMinorResolventTrace i z.re hz.ne'
  have hU : Measurable U := (hm.sub_const _).norm
  have hJ := integrable_abs_im_normalizedMinorResolventTrace u i t hz.ne'
  have hJb (w : UpperEntries n) : J w ≤ a⁻¹ :=
    (Complex.abs_im_le_norm _).trans (norm_normalizedMinorResolventTrace_le_inv_abs_height w i z.re hz.ne')
  have hUb (w : UpperEntries n) : U w ≤ 2/a :=
    (centered_normalizedMinorResolventTrace_event_bounds u i (t := t) ht hz.ne' hK hS hLocal).2 w
  have hUi (k : ℕ) : Integrable (fun w => U w^k) μ :=
    (integrable_const ((2/a)^k)).mono' (hU.pow_const k).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hUb w) _)
  have hUJi : Integrable (fun w => U w*J w) μ :=
    hJ.bdd_mul hU.aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hUb w)
  have hX (w : UpperEntries n) : ‖X w‖ = t*U w := by
    rw [show X w = (t : ℂ)*D w from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  have hW (w : UpperEntries n) : ‖W w‖ ≤ C := hTb _
  have hC₁ : ‖∫ w, W w*X w ∂μ‖ ≤ C*t*(b+(2/a)*p) := by
    calc
      _ ≤ (∫ w, (C*t)*U w ∂μ) := by
        apply norm_integral_le_of_norm_le
        · simpa only [pow_one] using (hUi 1).const_mul (C*t)
        · exact ae_of_all _ fun w => by
            rw [norm_mul,hX,mul_assoc]
            exact mul_le_mul_of_nonneg_right (hW w) (by positivity)
      _ ≤ _ := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC ht)
        have h := integral_norm_pow_centered_normalizedMinorResolventTrace_le_of_good u i ht hz.ne' 1 hK hS hLocal
        refine (by simpa only [pow_one] using h : (∫ w, U w ∂μ) ≤
          2*K/((n : ℝ)*a)+(2/a)*p+(2/a)*p).trans_eq ?_
        unfold b q
        ring
  have hC₃ : ‖∫ w, W w*(X w)^3 ∂μ‖ ≤ C*t^3*(b^3+(2/a)^3*p) := by
    calc
      _ ≤ (∫ w, (C*t^3)*U w^3 ∂μ) := by
        refine norm_integral_le_of_norm_le ((hUi 3).const_mul _) (ae_of_all _ fun w => ?_)
        rw [norm_mul,norm_pow,hX,mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_right (hW w) (by positivity)
      _ ≤ _ := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := integral_norm_pow_centered_normalizedMinorResolventTrace_le_of_good u i ht hz.ne' 3 hK hS hLocal
        refine h.trans_eq ?_
        have hb : 2*K/((n : ℝ)*a)+(2/a)*p = b := by unfold b q; ring
        change (2*K/((n : ℝ)*a)+(2/a)*p)^3+(2/a)^3*p = _
        rw [hb]
  have hS₂ : ‖∫ w, W w*X w*(G w*G w).trace ∂μ‖ ≤
      (C*t*(n : ℝ)/a)*(b*(M+q)+(2/a^2)*p) := by
    calc
      _ ≤ ∫ w, (C*t*(n : ℝ)/a)*(U w*J w) ∂μ := by
        refine norm_integral_le_of_norm_le (hUJi.const_mul _) (ae_of_all _ fun w => ?_)
        rw [norm_mul,norm_mul,hX]
        refine (mul_le_mul (mul_le_mul_of_nonneg_right (hW w) (by positivity))
          (norm_trace_square_minorResolvent_le_abs_im_normalizedTrace w i z.re hz.ne')
          (norm_nonneg _) (by positivity)).trans_eq ?_
        ring
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (integral_norm_centeredMinorTrace_mul_abs_im_le_of_good u i ht hz.ne' hM hK hFree hS hLocal)
          (by positivity)
  have hS₃ : ‖∫ w, W w*((G w)^3).trace ∂μ‖ ≤
      (C*(n : ℝ)/a^2)*(M+q+a⁻¹*p) := by
    calc
      _ ≤ ∫ w, (C*(n : ℝ)/a^2)*J w ∂μ := by
        refine norm_integral_le_of_norm_le (hJ.const_mul _) (ae_of_all _ fun w => ?_)
        rw [norm_mul]
        refine (mul_le_mul (hW w)
          (norm_trace_cube_minorResolvent_le_abs_im_normalizedTrace w i z.re hz.ne')
          (norm_nonneg _) hC).trans_eq ?_
        ring
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (integral_abs_im_normalizedMinorResolventTrace_le_of_good u i t hz.ne' hM hK hS hFree hLocal)
          (by positivity)
  rw [integral_mul_cube_centered_deformedShiftSchurDenominator u hu i ht z.re hz T hT hTb]
  let β := t/(n : ℝ)
  rw [show 2*t/(n : ℝ) = 2*β by unfold β; ring]
  let B₀ := ∫ w, W w*(X w)^3 ∂μ
  let B₁ := ∫ w, W w*X w ∂μ
  let B₂ := ∫ w, W w*X w*(G w*G w).trace ∂μ
  let B₃ := ∫ w, W w*((G w)^3).trace ∂μ
  change ‖B₀+3*Complex.ofReal (2*β)*B₁+6*(β : ℂ)^2*B₂+8*(β : ℂ)^3*B₃‖ ≤ _
  have hβ : 0 ≤ β := by unfold β; positivity
  have hB₁ : ‖3*Complex.ofReal (2*β)*B₁‖ ≤ 6*β*(C*t*(b+(2/a)*p)) := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hC₁ (by positivity)).trans_eq (by ring)
  have hB₂ : ‖6*(β : ℂ)^2*B₂‖ ≤ 6*β^2*((C*t*(n : ℝ)/a)*(b*(M+q)+(2/a^2)*p)) := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_pow,Complex.norm_real,Real.norm_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hS₂ (by positivity)
  have hB₃ : ‖8*(β : ℂ)^3*B₃‖ ≤ 8*β^3*((C*(n : ℝ)/a^2)*(M+q+a⁻¹*p)) := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_pow,Complex.norm_real,Real.norm_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hS₃ (by positivity)
  calc
    _ ≤ ‖B₀‖+‖3*Complex.ofReal (2*β)*B₁‖+‖6*(β : ℂ)^2*B₂‖+‖8*(β : ℂ)^3*B₃‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ C*t^3*(b^3+(2/a)^3*p)+6*β*(C*t*(b+(2/a)*p))+
        6*β^2*((C*t*(n : ℝ)/a)*(b*(M+q)+(2/a^2)*p))+
        8*β^3*((C*(n : ℝ)/a^2)*(M+q+a⁻¹*p)) :=
      add_le_add (add_le_add (add_le_add hC₃ hB₁) hB₂) hB₃
    _ = _ := by
      unfold β
      field_simp [hN.ne',ha.ne']

end LevyProbe
