module

public import Gaussian.DeformedShiftVarianceContourHilbertIdentity
public import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform regularization and finite-endpoint errors for the positive
Hilbert variance on the actual mesoscopic window. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace LevyProbe

theorem abs_deformedShiftVarianceContourRegularizedEnergy_sub_le
    {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ≥0} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hL : LipschitzOnWith K f (Icc (-T) T)) :
    let E := deformedShiftVarianceContourHilbertEnergyKernel ε
    |(∫ x in Icc (-T) T, ∫ y in Icc (-T) T, (f x-f y)^2*E (x-y)) -
      mesoscopicDifferenceEnergy f T| ≤ 6*Real.pi*(K:ℝ)^2*ε*T := by
  intro E
  let S := Icc (-T) T
  let μ := (volume : Measure ℝ).restrict S
  let A (x y : ℝ) := (f x-f y)^2*E (x-y)
  let B := mesoscopicDifferenceQuotientSq f
  let p (x y : ℝ) := ε^2/((x-y)^2+ε^2)
  let a (x : ℝ) := ∫ y, A x y ∂μ
  let b (x : ℝ) := ∫ y, B x y ∂μ
  let M := 3*(K:ℝ)^2
  let C := M*(Real.pi*ε)
  have hE : Continuous E := continuous_deformedShiftVarianceContourHilbertEnergyKernel hε
  have hA : Continuous (Function.uncurry A) := by unfold Function.uncurry A; fun_prop
  have ha : Integrable a μ := by
    have h : Integrable (Function.uncurry A) (μ.prod μ) := by
      dsimp only [μ]
      rw [Measure.prod_restrict,← Measure.volume_eq_prod]
      exact hA.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact MeasureTheory.Integrable.integral_prod_left h
  have hb : Integrable b μ := integrableOn_mesoscopicDifferenceEnergy_integrand hf.measurable hL
  have hI (x : ℝ) : Integrable (fun y => A x y) μ :=
    (hA.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc
  have hp (x : ℝ) : Integrable (fun y => p x y) μ := by
    have h : Continuous (fun y => p x y) :=
      continuous_const.div (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        (fun y => by positivity)
    exact h.continuousOn.integrableOn_compact isCompact_Icc
  have hC : 0 ≤ M := by unfold M; positivity
  have hBound (x : ℝ) (hx : x ∈ S) : |a x-b x| ≤ C := by
    have hQ : Integrable (B x) μ := integrableOn_mesoscopicDifferenceQuotientSq hf.measurable hL hx
    change |(∫ y, A x y ∂μ)-(∫ y, B x y ∂μ)| ≤ _
    rw [← integral_sub (hI x) hQ]
    calc
      _ ≤ ∫ y, |A x y-B x y| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ:=μ) (fun y => A x y-B x y))
      _ ≤ ∫ y, M*p x y ∂μ := by
        apply integral_mono_ae ((hI x).sub hQ).abs ((hp x).const_mul M)
        filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc)] with y hy
        exact abs_deformedShiftVarianceContourEnergy_sub_mesoscopic_le hL hx hy hε
      _ ≤ C := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (integral_Icc_deformedShiftVarianceContourPoisson_le hε x (by linarith)) hC
  change |(∫ x, a x ∂μ)-(∫ x, b x ∂μ)| ≤ _
  rw [← integral_sub ha hb]
  calc
    _ ≤ ∫ x, |a x-b x| ∂μ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=μ) (fun x => a x-b x))
    _ ≤ ∫ _x, C ∂μ := by
      apply integral_mono_ae (ha.sub hb).abs (integrable_const C)
      filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc)] with x hx
      exact hBound x hx
    _ = _ := by
      change (∫ x in Icc (-T) T, C) = _
      rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
      unfold C M
      ring

private theorem abs_deformedShiftVarianceContourHilbertKernel_le_inv_abs (ε : ℝ) {d : ℝ}
    (hd : d ≠ 0) : |deformedShiftVarianceContourHilbertKernel ε d| ≤ |d|⁻¹ := by
  have hD : 0 < d^2 := sq_pos_of_ne_zero hd
  unfold deformedShiftVarianceContourHilbertKernel
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ d^2+ε^2)]
  calc
    _ ≤ |d|/d^2 := div_le_div_of_nonneg_left (abs_nonneg _) hD (le_add_of_nonneg_right (sq_nonneg ε))
    _ = _ := by rw [← sq_abs d,pow_two,div_mul_cancel_left₀ (abs_pos.mpr hd).ne']

theorem abs_deformedShiftVarianceContourHilbertBoundary_le
    {f : ℝ → ℝ} (hf : Continuous f) {T ε M : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hM : 0 ≤ M) (hB : ∀ x ∈ Icc (-T) T, |f x| ≤ M)
    (hLeft : ∀ x ∈ Icc (-T) (-T/2), f x=f (-T))
    (hRight : ∀ x ∈ Icc (T/2) T, f x=f T) :
    let H := deformedShiftVarianceContourHilbertKernel ε
    |∫ x in Icc (-T) T, f x*((f T-f x)*H (x-T)-(f (-T)-f x)*H (x-(-T)))| ≤ 16*M^2 := by
  intro H
  let S := Icc (-T) T
  let F (x : ℝ) := f x*((f T-f x)*H (x-T)-(f (-T)-f x)*H (x-(-T)))
  have hH : Continuous H := continuous_deformedShiftVarianceContourHilbertKernel hε
  have hF : IntegrableOn F S := (show Continuous F by unfold F; fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have hT₂ : 0 < T/2 := half_pos hT
  have hEndpoints : -T ≤ T := by linarith
  have hTerm (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S)
      (hAway : f y ≠ f x → T/2 ≤ |x-y|) :
      |(f y-f x)*H (x-y)| ≤ 2*M*(2/T) := by
    by_cases heq : f y = f x
    · rw [heq,sub_self,zero_mul,abs_zero]
      positivity
    have hd := hAway heq
    have hDiff : |f y-f x| ≤ 2*M := (abs_sub _ _).trans (by linarith [hB y hy,hB x hx])
    rw [abs_mul]
    apply mul_le_mul hDiff _ (abs_nonneg _) (by positivity)
    calc
      _ ≤ |x-y|⁻¹ := abs_deformedShiftVarianceContourHilbertKernel_le_inv_abs _
        (abs_pos.mp (hT₂.trans_le hd))
      _ ≤ (T/2)⁻¹ := (inv_le_inv₀ (hT₂.trans_le hd) hT₂).mpr hd
      _ = _ := by ring
  have hPoint (x : ℝ) (hx : x ∈ S) : |F x| ≤ 8*M^2/T := by
    have hR := hTerm x hx T (right_mem_Icc.mpr hEndpoints) (fun h => by
      have ht : x < T/2 := lt_of_not_ge (fun hx' => h (hRight x ⟨hx',hx.2⟩).symm)
      rw [abs_of_neg (by linarith : x-T < 0)]
      linarith)
    have hL := hTerm x hx (-T) (left_mem_Icc.mpr hEndpoints) (fun h => by
      have ht : -T/2 < x := lt_of_not_ge (fun hx' => h (hLeft x ⟨hx.1,hx'⟩).symm)
      rw [abs_of_pos (by linarith : 0 < x-(-T))]
      linarith)
    unfold F
    rw [abs_mul]
    refine (mul_le_mul (hB x hx) ((abs_sub _ _).trans (add_le_add hR hL))
      (abs_nonneg _) hM).trans_eq ?_
    ring
  change |∫ x in S, F x| ≤ _
  calc
    _ ≤ ∫ x in S, |F x| := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=volume.restrict S) F)
    _ ≤ ∫ _x in S, 8*M^2/T := by
      apply setIntegral_mono_on hF.abs (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        measurableSet_Icc
      exact hPoint
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,show volume.real S = 2*T by
        dsimp only [S,measureReal_def]
        rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
        ring]
      field_simp [hT.ne']
      ring

/-- The actual two-sided regularized Hilbert quantity is bounded below by
the positive difference energy, up to its finite cutoff errors. -/
theorem deformedShiftVarianceContourHilbert_ge_energy_sub_endpoint
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ≥0} {T ε M : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hL : LipschitzOnWith K f (Icc (-T) T))
    (hM : 0 ≤ M) (hB : ∀ x ∈ Icc (-T) T, |f x| ≤ M)
    (hLeft : ∀ x ∈ Icc (-T) (-T/2), f x=f (-T))
    (hRight : ∀ x ∈ Icc (T/2) T, f x=f T) :
    let H := deformedShiftVarianceContourHilbertKernel ε
    (1/2:ℝ)*mesoscopicDifferenceEnergy f T - (3*Real.pi*(K:ℝ)^2*ε*T+16*M^2) ≤
      ∫ x in Icc (-T) T, f x*(∫ y in Icc (-T) T, deriv f y*H (x-y)) := by
  intro H
  rw [integral_integral_deformedShiftVarianceContourHilbert_eq_energy_add_boundary hf hε (by linarith : -T ≤ T)]
  have hE := (abs_le.mp (abs_deformedShiftVarianceContourRegularizedEnergy_sub_le hf.continuous hT hε hL)).1
  have hBd := (abs_le.mp (abs_deformedShiftVarianceContourHilbertBoundary_le hf.continuous hT hε hM
    hB hLeft hRight)).1
  linarith only [hE,hBd]

end LevyProbe
