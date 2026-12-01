module

public import Limiting.AngularBetaConstant

/-! The angular beta operator at the real endpoint, first on monomials. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

private def angularEndpointCompensation (β : ℝ) (m : ℕ) (l : ℝ) : ℝ :=
  angularBetaWeight (-β) β l * (1-(1-l)^(β+(m:ℝ)))

private theorem integral_betaWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ioo (0:ℝ) 1, angularBetaWeight a b x) = beta a b := by
  let : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have h := integral_angularBetaWeight_eq_betaMeasure ha hb (fun _ => (1:ℂ))
  simp only [Complex.real_smul,mul_one,integral_const,probReal_univ,one_smul] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_inj.mp h

private theorem angularEndpointCompensation_succ (β : ℝ) (m : ℕ)
    {l : ℝ} (hl : l ∈ Ioo 0 1) :
    angularEndpointCompensation β (m+1) l = angularEndpointCompensation β m l +
      angularBetaWeight (1-β) (2*β+(m:ℝ)) l := by
  have hs := sub_pos.mpr hl.2
  have hE : (1-l)^(β+((m+1:ℕ):ℝ)) = (1-l)^(β+(m:ℝ))*(1-l) := by
    have he : β+((m+1:ℕ):ℝ)=(β+(m:ℝ))+1 := by push_cast; ring
    rw [he,Real.rpow_add hs,Real.rpow_one]
  unfold angularEndpointCompensation angularBetaWeight
  rw [hE]
  have hW : l^(-β-1)*(1-l)^(β-1) * (l*(1-l)^(β+(m:ℝ))) =
      l^(1-β-1)*(1-l)^(2*β+(m:ℝ)-1) := by
    calc
      _ = (l^(-β-1)*l^(1:ℝ))*( (1-l)^(β-1)*(1-l)^(β+(m:ℝ))) := by rw [Real.rpow_one]; ring
      _ = _ := by
        rw [← Real.rpow_add hl.1,← Real.rpow_add hs]
        congr 1 <;> congr 1 <;> ring
  rw [← hW]
  ring

private theorem integrable_angularEndpointCompensation {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∀ m : ℕ, IntegrableOn (angularEndpointCompensation β m) (Ioo (0:ℝ) 1) := by
  intro m
  induction m with
  | zero =>
    have hM : Measurable (angularEndpointCompensation β 0) := by
      unfold angularEndpointCompensation angularBetaWeight
      fun_prop
    refine (integrableOn_angularBetaWeight (sub_pos.mpr hβ₁) hβ).mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have hs : 0 < 1-l := sub_pos.mpr hl.2
    have hs₁ : 1-l ≤ 1 := by linarith [hl.1]
    have hp : 1-l ≤ (1-l)^β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs₁ hβ₁.le
    have hp₁ : (1-l)^β ≤ 1 := Real.rpow_le_one hs.le hs₁ hβ.le
    have hW : angularBetaWeight (-β) β l*l = angularBetaWeight (1-β) β l := by
      have hP : l^(-β-1)*l = l^(1-β-1) := by
        calc
          _ = l^(-β-1)*l^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hl.1]; congr 1; ring
      unfold angularBetaWeight
      rw [show l^(-β-1)*(1-l)^(β-1)*l = (l^(-β-1)*l)*(1-l)^(β-1) by ring,hP]
    unfold angularEndpointCompensation
    simp only [Nat.cast_zero,add_zero]
    rw [Real.norm_of_nonneg (mul_nonneg (angularBetaWeight_nonneg hl) (sub_nonneg.mpr hp₁)),← hW]
    exact mul_le_mul_of_nonneg_left (by linarith) (angularBetaWeight_nonneg hl)
  | succ m hm =>
    have hB := integrableOn_angularBetaWeight (sub_pos.mpr hβ₁)
      (show 0 < 2*β+(m:ℝ) by positivity)
    refine (hm.add hB).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact (angularEndpointCompensation_succ β m hl).symm

private theorem angularBetaIncrement_monomial_right (β : ℝ) (m : ℕ) {v : ℝ} (_hv : 0 < v) :
    angularBetaIncrement β (fun x => (x:ℂ)^m) 1 v =
      (v:ℂ)^m * ((∫ l in Ioo (0:ℝ) 1, angularEndpointCompensation β m l : ℝ) : ℂ) := by
  unfold angularBetaIncrement
  rw [← integral_complex_ofReal,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro l hl
  have hs : 0 < 1-l := sub_pos.mpr hl.2
  have hPow : (((1-l)^β:ℝ):ℂ)*((1-l:ℝ):ℂ)^m = (((1-l)^(β+(m:ℝ)):ℝ):ℂ) := by
    rw [Real.rpow_add hs,Real.rpow_natCast,Complex.ofReal_mul,Complex.ofReal_pow]
  simp only [angularBetaArgument,sub_self,mul_zero,add_zero,Complex.ofReal_mul,mul_pow,
    Complex.real_smul,angularEndpointCompensation,angularBetaWeight,Complex.ofReal_sub,Complex.ofReal_one]
  have hPow' : (((1-l)^β:ℝ):ℂ)*(1-(l:ℂ))^m = (((1-l)^(β+(m:ℝ)):ℝ):ℂ) := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using hPow
  rw [show -1-β = -β-1 by ring,
    ← mul_assoc (((1-l)^β:ℝ):ℂ) ((1-(l:ℂ))^m) ((v:ℂ)^m), hPow']
  ring

private theorem angularBetaOperator_monomial_formula {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    angularBetaOperator β (fun x => (x:ℂ)^m) 1 =
      ((Real.Gamma β : ℂ)^2)⁻¹ * ((beta (β+(m:ℝ)) β : ℂ) *
        ((∫ l in Ioo (0:ℝ) 1, angularEndpointCompensation β m l : ℝ) : ℂ)) := by
  let A := ((∫ l in Ioo (0:ℝ) 1, angularEndpointCompensation β m l : ℝ) : ℂ)
  unfold angularBetaOperator
  congr 1
  rw [← integral_betaWeight (show 0 < β+(m:ℝ) by positivity) hβ,
    ← integral_complex_ofReal,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  change (angularBetaWeight β β v : ℝ) • angularBetaIncrement β (fun x => (x:ℂ)^m) 1 v =
    (angularBetaWeight (β+(m:ℝ)) β v:ℂ) * A
  have hW : (angularBetaWeight β β v:ℂ)*(v:ℂ)^m =
      (angularBetaWeight (β+(m:ℝ)) β v:ℂ) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_inj]
    unfold angularBetaWeight
    rw [show v^(β-1)*(1-v)^(β-1)*v^m = (v^(β-1)*v^m)*(1-v)^(β-1) by ring,
      ← Real.rpow_natCast v m,← Real.rpow_add hv.1,show β-1+(m:ℝ)=β+(m:ℝ)-1 by ring]
  rw [angularBetaIncrement_monomial_right β m hv.1,Complex.real_smul,← mul_assoc,hW]


private theorem integral_angularEndpointCompensation {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∀ m : ℕ, (∫ l in Ioo (0:ℝ) 1, angularEndpointCompensation β m l) =
      Real.Gamma (1-β)*Real.Gamma (2*β+(m:ℝ))/(β*Real.Gamma (β+(m:ℝ))) := by
  intro m
  induction m with
  | zero =>
    have h := angularBetaOperator_monomial_formula hβ 0
    simp only [pow_zero,Nat.cast_zero,add_zero,angularBetaOperator_one hβ hβ₁
      (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)] at h
    rw [← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_mul,← Complex.ofReal_mul,
      Complex.ofReal_inj] at h
    have hb : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hb₂ : Real.Gamma (2*β) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    unfold beta at h
    rw [show β+β=2*β by ring] at h
    simp only [Nat.cast_zero,add_zero]
    field_simp [hβ.ne',hb,hb₂] at h ⊢
    linear_combination -h
  | succ m hm =>
    have h1 := integrable_angularEndpointCompensation hβ hβ₁ m
    have h2 := integrableOn_angularBetaWeight (sub_pos.mpr hβ₁)
      (show 0 < 2*β+(m:ℝ) by positivity)
    have hEq : (∫ l in Ioo (0:ℝ) 1, angularEndpointCompensation β (m+1) l) =
        (∫ l in Ioo (0:ℝ) 1, angularEndpointCompensation β m l) +
          beta (1-β) (2*β+(m:ℝ)) := by
      rw [← integral_betaWeight (sub_pos.mpr hβ₁) (show 0 < 2*β+(m:ℝ) by positivity),
        ← integral_add h1 h2]
      exact setIntegral_congr_fun measurableSet_Ioo fun l hl => angularEndpointCompensation_succ β m hl
    rw [hEq,hm,ProbabilityTheory.beta,
      show 1-β+(2*β+(m:ℝ)) = β+(m:ℝ)+1 by ring,
      show β+((m+1:ℕ):ℝ) = β+(m:ℝ)+1 by push_cast; ring,
      show 2*β+((m+1:ℕ):ℝ) = 2*β+(m:ℝ)+1 by push_cast; ring,
      Real.Gamma_add_one (show β+(m:ℝ) ≠ 0 by positivity),
      Real.Gamma_add_one (show 2*β+(m:ℝ) ≠ 0 by positivity)]
    field_simp [hβ.ne',(Real.Gamma_pos_of_pos (show 0 < β+(m:ℝ) by positivity)).ne']
    ring

/-- `s1zomegammualpha`: the beta operator evaluates each monomial at the
real endpoint, with the exact constant-mode normalization. -/
theorem angularBetaOperator_monomial_right {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (m : ℕ) :
    angularBetaOperator β (fun x => (x:ℂ)^m) 1 =
      ((Real.Gamma (1-β)/(β*Real.Gamma β):ℝ):ℂ) := by
  rw [angularBetaOperator_monomial_formula hβ m,integral_angularEndpointCompensation hβ hβ₁,
    ← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_inj]
  unfold beta
  rw [show β+(m:ℝ)+β=2*β+(m:ℝ) by ring]
  field_simp [hβ.ne',(Real.Gamma_pos_of_pos hβ).ne',
    (Real.Gamma_pos_of_pos (show 0 < β+(m:ℝ) by positivity)).ne',
    (Real.Gamma_pos_of_pos (show 0 < 2*β+(m:ℝ) by positivity)).ne']

end LevyProbe
