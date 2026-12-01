module

public import Gaussian.DeformedShiftExceptionalMoments
public import Gaussian.ShiftCauchySchwarz
import Mathlib.MeasureTheory.Function.L2Space

/-! The square-mean estimates for the second-order reciprocal error in
the linear minor phase term. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The quadratic reciprocal residual has the good-event denominator
floor in its square mean. The exceptional fourth moment is obtained from
the actual eighth moment. -/
theorem integral_norm_sq_schur_quadraticRemainder_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → ℂ} (hA : Measurable A) {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (hDirect : ∀ w, a ≤ ‖A w‖)
    {S : Set Ω} (hS : MeasurableSet S) (hFloor : ∀ w ∈ S, L ≤ ‖A w‖)
    (h₄ : Integrable (fun w => ‖A w-a₀‖^4) μ)
    (h₈ : Integrable (fun w => ‖A w-a₀‖^8) μ) :
    let D (w : Ω) := A w-a₀
    let Q (w : Ω) := D w^2/(a₀^2*A w)
    MemLp Q 2 μ ∧
      (∫ w, ‖Q w‖^2 ∂μ) ≤
        ((∫ w, ‖D w‖^4 ∂μ)/L^2+
          Real.sqrt (∫ w, ‖D w‖^8 ∂μ)*Real.sqrt (μ.real Sᶜ)/a^2)/‖a₀‖^4 := by
  intro D Q
  have h₀ : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀
  have hD : Measurable D := hA.sub_const a₀
  have hQ : Measurable Q := (hD.pow_const 2).div (hA.const_mul _)
  let F (w : Ω) := ‖Q w‖^2
  have hPoint {m : ℝ} (hm : 0 < m) (w : Ω) (hM : m ≤ ‖A w‖) :
      F w ≤ (m^2*‖a₀‖^4)⁻¹*‖D w‖^4 := by
    unfold F Q
    rw [norm_div,norm_mul,norm_pow (D w),norm_pow a₀,div_pow,← pow_mul,mul_pow,← pow_mul]
    calc
      _ ≤ ‖D w‖^4/(‖a₀‖^4*m^2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hM 2) (by positivity))
      _ = _ := by ring
  have hF : Integrable F μ :=
    (h₄.const_mul ((a^2*‖a₀‖^4)⁻¹)).mono' (hQ.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hPoint ha w (hDirect w))
  refine ⟨(memLp_two_iff_integrable_sq_norm hQ.aestronglyMeasurable).2 hF,?_⟩
  have hGood : (∫ w in S, F w ∂μ) ≤ (L^2*‖a₀‖^4)⁻¹*(∫ w in S, ‖D w‖^4 ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hF.integrableOn (h₄.const_mul _).integrableOn
      (ae_restrict_of_forall_mem hS fun w hw => hPoint hL w (hFloor w hw))
  have hBad : (∫ w in Sᶜ, F w ∂μ) ≤ (a^2*‖a₀‖^4)⁻¹*(∫ w in Sᶜ, ‖D w‖^4 ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hF.integrableOn (h₄.const_mul _).integrableOn
      (ae_of_all _ fun w => hPoint ha w (hDirect w))
  change (∫ w, F w ∂μ) ≤ _
  rw [← integral_add_compl hS hF]
  refine ((add_le_add hGood hBad).trans (add_le_add (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral h₄ (ae_of_all _ fun _ => by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (setIntegral_norm_pow_four_le_sqrt_eighth_moment hD h₈ Sᶜ)
      (by positivity)))).trans_eq ?_
  ring

/-- Centering the reciprocal error costs at most twice its square mean
when paired against the deleted linear statistic and a bounded phase. -/
theorem norm_integral_mul_sub_mean_le_two_root_secondMoments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Ω → ℂ} (hP : Measurable P) (hP₁ : ∀ w, ‖P w‖ ≤ 1)
    {D : Ω → ℝ} (hD : MemLp D 2 μ) (hQ : MemLp Q 2 μ) :
    ‖∫ w, P w*(D w : ℂ)*(Q w-(∫ v, Q v ∂μ)) ∂μ‖ ≤
      2*Real.sqrt (∫ w, (D w)^2 ∂μ)*Real.sqrt (∫ w, ‖Q w‖^2 ∂μ) := by
  let U (w : Ω) := P w*(D w : ℂ)
  let m := ∫ v, Q v ∂μ
  have hUm : AEStronglyMeasurable U μ :=
    hP.aestronglyMeasurable.mul hD.ofReal.aestronglyMeasurable
  have hU : MemLp U 2 μ := hD.of_le hUm
    (ae_of_all _ fun w => by
      unfold U
      rw [norm_mul,Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hP₁ w))
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hUQ : Integrable (fun w => U w*Q w) μ :=
    memLp_one_iff_integrable.1 (hU.fun_mul hQ (r := 1))
  have hUi : Integrable U μ := hU.integrable (by norm_num)
  have hOne : MemLp (fun _ : Ω => (1:ℝ)) 2 μ := memLp_const _
  have hUabs (w : Ω) : ‖U w‖ ≤ ‖D w‖ := by
    unfold U
    rw [norm_mul,Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (hP₁ w)
  have h₁ : ‖∫ w, U w*Q w ∂μ‖ ≤
      Real.sqrt (∫ w, (D w)^2 ∂μ)*Real.sqrt (∫ w, ‖Q w‖^2 ∂μ) := by
    have h := norm_integral_le_sqrt_integral_sq_mul_of_bound hD hQ
      (Z := fun w => U w*Q w) (ae_of_all _ fun w => by rw [norm_mul]; gcongr; exact hUabs w)
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have h₂ : ‖∫ w, U w ∂μ‖ ≤ Real.sqrt (∫ w, (D w)^2 ∂μ) := by
    have h := norm_integral_le_sqrt_integral_sq_mul_of_bound hD hOne
      (Z := U) (ae_of_all _ fun w => by rw [norm_one,mul_one]; exact hUabs w)
    simpa only [Real.norm_eq_abs,sq_abs,abs_one,one_pow,integral_const,probReal_univ,one_smul,
      Real.sqrt_one,mul_one] using h
  have hm : ‖m‖ ≤ Real.sqrt (∫ w, ‖Q w‖^2 ∂μ) := by
    have h := norm_integral_le_sqrt_integral_sq_mul_of_bound hQ hOne
      (Z := Q) (ae_of_all _ fun w => by rw [norm_one,mul_one])
    simpa only [norm_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one,mul_one] using h
  change ‖∫ w, U w*(Q w-m) ∂μ‖ ≤ _
  simp_rw [mul_sub]
  rw [integral_sub hUQ (hUi.mul_const _),integral_mul_const]
  have h₃ : ‖(∫ w, U w ∂μ)*m‖ ≤
      Real.sqrt (∫ w, (D w)^2 ∂μ)*Real.sqrt (∫ w, ‖Q w‖^2 ∂μ) := by
    rw [norm_mul]
    exact mul_le_mul h₂ hm (norm_nonneg _) (Real.sqrt_nonneg _)
  exact ((norm_sub_le _ _).trans (add_le_add h₁ h₃)).trans_eq (by ring)

end LevyProbe
