module

public import Gaussian.DeformedShiftCovarianceHolomorphic
public import Gaussian.DeformedShiftNonrealTraceResponse
public import Gaussian.DeformedShiftSchurCenter
public import Gaussian.DeformedShiftResponseHigherMoments
public import Gaussian.DeformedShiftSchurHigherIntegrability
import Gaussian.GOEConditioning

/-! The actual centered full-minus-minor trace has the two exact
linear terms and two integrable reciprocal errors used in T2. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- The true unnormalized trace deletion is the negative of the
Schur inverse times its row response. -/
theorem deformedShiftDeletionTrace_eq_neg_inv_mul_response
    {n : ℕ} (w : UpperEntries n) (i : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    deformedShiftDeletionTrace i z w =
      -(deformedShiftSchurDenominator w i z.re z.im)⁻¹*
        (1+deformedShiftSchurTraceResponse w i z.re z.im) := by
  rw [deformedShiftDeletionTrace_eq_normalized,traceResolvent_sub_normalizedMinor_eq_schurTraceResponse_of_ne w i z.re hz,
    inv_deformedShiftSchurDenominator_eq_neg_diagonalResolvent,neg_neg]

/-- The exact centered deletion covariance against a square-integrable
weight. The denominator and response have the actual Gaussian law. -/
theorem deformedShiftComplexDeletionCovariance_eq_T2_expansion
    {n : ℕ} (u : UpperEntries n) (hu : ∀ j k, j ≠ k → symmetricFill u j k = 0)
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≠ 0)
    {W : UpperEntries n → ℂ} (hW : MemLp W 2 (gaussianFrom u t)) :
    let μ := gaussianFrom u t
    let A (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re z.im
    let B (w : UpperEntries n) := deformedShiftSchurTraceResponse w i z.re z.im
    let a := ∫ w, A w ∂μ
    let b := ∫ w, B w ∂μ
    let X (w : UpperEntries n) := A w-a
    let Y (w : UpperEntries n) := B w-b
    let U (w : UpperEntries n) := X w*Y w
    let V (w : UpperEntries n) := X w^2*(1+B w)/A w
    a ≠ 0 →
    deformedShiftComplexDeletionCovariance μ i W z =
      -(∫ w, W w*Y w ∂μ)/a+(1+b)/(a^2)*(∫ w, W w*X w ∂μ)+
        (∫ w, W w*(U w-(∫ v, U v ∂μ)) ∂μ)/a^2-
        (∫ w, W w*(V w-(∫ v, V v ∂μ)) ∂μ)/a^2 := by
  intro μ A B a b X Y U V ha
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let _ : ENNReal.HolderTriple 8 8 4 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let _ : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hη : 0 < |z.im| := abs_pos.mpr hz
  have hAmin (w : UpperEntries n) : |z.im| ≤ ‖A w‖ :=
    abs_height_le_norm_deformedShiftSchurDenominator w i z.re hz
  have hAne (w : UpperEntries n) : A w ≠ 0 := norm_pos_iff.mp (hη.trans_le (hAmin w))
  have hA₂ : MemLp A 2 μ :=
    memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz (by decide : 0 < (2:ℕ))
  have hA₄ : MemLp A 4 μ :=
    memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz (by decide : 0 < (4:ℕ))
  have hA₈ : MemLp A 8 μ :=
    memLp_deformedShiftSchurDenominator_nat_of_ne u hu i ht hz (by decide : 0 < (8:ℕ))
  have hB₂ : MemLp B 2 μ :=
    memLp_deformedShiftSchurTraceResponse_nat_of_ne u hu i ht hz (by decide : 0 < (2:ℕ))
  have hB₄ : MemLp B 4 μ :=
    memLp_deformedShiftSchurTraceResponse_nat_of_ne u hu i ht hz (by decide : 0 < (4:ℕ))
  have hX₂ : MemLp X 2 μ := hA₂.sub (memLp_const a)
  have hX₄ : MemLp X 4 μ := hA₄.sub (memLp_const a)
  have hX₈ : MemLp X 8 μ := hA₈.sub (memLp_const a)
  have hY₂ : MemLp Y 2 μ := hB₂.sub (memLp_const b)
  have hY₄ : MemLp Y 4 μ := hB₄.sub (memLp_const b)
  have hU₂ : MemLp U 2 μ := hX₄.fun_mul hY₄
  have hXX : MemLp (fun w => X w^2) 4 μ := by
    simpa only [pow_two] using hX₈.fun_mul hX₈ (r := 4)
  have hNum : MemLp (fun w => X w^2*(1+B w)) 2 μ :=
    hXX.fun_mul ((memLp_const (1:ℂ)).add hB₄)
  have hAm : Measurable A := ((continuous_resolventEntry i i z.re z.im hz).measurable.inv).neg
  have hV₂ : MemLp V 2 μ := hNum.of_le_mul (c := |z.im|⁻¹)
    ((hNum.aestronglyMeasurable.mul hAm.inv.aestronglyMeasurable).congr
      (ae_of_all _ fun w => by simp only [V,Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv]))
    (ae_of_all _ fun w => by
      unfold V
      rw [norm_div,div_eq_mul_inv,mul_comm |z.im|⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hη (hAmin w)) (norm_nonneg _))
  let F (w : UpperEntries n) := (A w)⁻¹*(1+B w)
  let M := deformedShiftDeletionTrace i z
  obtain ⟨_,hE⟩ := ae_centered_inv_mul_one_add_eq_schur_center_expansion
    (hA₂.integrable (by norm_num)) (hB₂.integrable (by norm_num)) (ae_of_all _ hAne) ha
    (hU₂.integrable (by norm_num)) (hV₂.integrable (by norm_num))
  have hMF (w : UpperEntries n) : M w = -F w := by
    rw [show M w = -(A w)⁻¹*(1+B w) from deformedShiftDeletionTrace_eq_neg_inv_mul_response w i hz]
    unfold F
    rw [neg_mul]
  let J₁ (w : UpperEntries n) := -(W w*Y w)/a
  let J₂ (w : UpperEntries n) := ((1+b)/(a^2))*(W w*X w)
  let J₃ (w : UpperEntries n) := W w*(U w-(∫ v, U v ∂μ))/a^2
  let J₄ (w : UpperEntries n) := W w*(V w-(∫ v, V v ∂μ))/a^2
  have hP {Q : UpperEntries n → ℂ} (hQ : MemLp Q 2 μ) : Integrable (fun w => W w*Q w) μ :=
    memLp_one_iff_integrable.1 (hW.fun_mul hQ (r := 1))
  have hJ₁ : Integrable J₁ μ := (hP hY₂).neg.div_const _
  have hJ₂ : Integrable J₂ μ := (hP hX₂).const_mul _
  have hJ₃ : Integrable J₃ μ := (hP (hU₂.sub (memLp_const _))).div_const _
  have hJ₄ : Integrable J₄ μ := (hP (hV₂.sub (memLp_const _))).div_const _
  have hEq : (fun w => W w*(M w-(∫ v, M v ∂μ))) =ᵐ[μ] J₁+J₂+J₃-J₄ := by
    filter_upwards [hE] with w hw
    change F w-(∫ v, F v ∂μ) = Y w / a-(1+b)*X w/a^2-
      (U w-(∫ v, U v ∂μ))/a^2+(V w-(∫ v, V v ∂μ))/a^2 at hw
    simp_rw [hMF,integral_neg]
    rw [show -F w-(-(∫ v, F v ∂μ)) = -(F w-(∫ v, F v ∂μ)) by ring,hw]
    simp only [Pi.add_apply,Pi.sub_apply,J₁,J₂,J₃,J₄]
    ring
  change (∫ w, W w*(M w-(∫ v, M v ∂μ)) ∂μ) = _
  rw [integral_congr_ae hEq,integral_sub' ((hJ₁.add hJ₂).add hJ₃) hJ₄,
    integral_add' (hJ₁.add hJ₂) hJ₃,integral_add' hJ₁ hJ₂]
  simp only [J₁,J₂,J₃,J₄,integral_div,integral_neg,integral_const_mul]

end LevyProbe
