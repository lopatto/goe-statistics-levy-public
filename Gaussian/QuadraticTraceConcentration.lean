module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.HansonWright

/-! The Gaussian row quadratic trace estimate used in the deformed-matrix local law. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix.Norms.L2Operator NNReal

namespace LevyProbe

/-- Evaluate a complex resolvent quadratic form on a real row. -/
def realRowQuadraticForm {J : Type*} [Fintype J] (A : Matrix J J ℂ) (x : J → ℝ) : ℂ :=
  (fun j => (x j : ℂ)) ⬝ᵥ (A *ᵥ (fun j => (x j : ℂ)))

private theorem norm_l2Op_le_sqrt_sum_norm_sq {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) : ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖^2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h : ‖∑ j, A i j * x.ofLp j‖ ≤ ∑ j, ‖A i j‖ * ‖x.ofLp j‖ := by
    simpa only [norm_mul] using (norm_sum_le Finset.univ fun j => A i j * x.ofLp j)
  refine (pow_le_pow_left₀ (norm_nonneg _) h (2 : ℕ)).trans ?_
  simpa only [Finset.sum_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖x.ofLp j‖)

private theorem integral_sq_standardGaussian :
    (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) _ from measurable_id.aemeasurable)] at h
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h

private theorem iIndepFun_complexSubgaussian_realRow {J : Type*} [Fintype J]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hSub : HasSubgaussianMGF id 1 μ) :
    let P := Measure.pi fun _ : J => μ
    let Z := fun (j : J) (x : J → ℝ) => (x j : ℂ)
    iIndepFun Z P ∧
      ∀ (j : J) (u : ℂ), HasSubgaussianMGF (fun x => (star u * Z j x).re) (‖u‖₊^2 * 1) P := by
  intro P Z
  let X (j : J) (x : J → ℝ) := x j
  have hX : iIndepFun X P := iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hLaw (j : J) : HasLaw (X j) μ P := by
    have h : MeasurePreserving (X j) P μ := measurePreserving_eval _ j
    exact ⟨h.measurable.aemeasurable,h.map_eq⟩
  have hSubX (j : J) : HasSubgaussianMGF (X j) 1 P :=
    HasSubgaussianMGF.of_map (measurable_pi_apply j).aemeasurable (by rwa [(hLaw j).map_eq])
  have hInd : iIndepFun Z P := hX.comp (fun _ (x : ℝ) => (x : ℂ))
    (fun _ => Complex.continuous_ofReal.measurable)
  have hZ (j : J) (u : ℂ) :
      HasSubgaussianMGF (fun x => (star u * Z j x).re) (‖u‖₊^2 * 1) P := by
    have hh := (hSubX j).const_mul u.re
    have he : (fun x => (star u * Z j x).re) = fun x => u.re*X j x := by
      ext x
      simp [Z,X,Complex.mul_re]
    rw [he]
    refine ⟨hh.integrable_exp_mul, fun s => (hh.mgf_le s).trans ?_⟩
    apply Real.exp_le_exp.mpr
    let c : ℝ≥0 := ⟨u.re^2, sq_nonneg u.re⟩
    change ((c*1 : ℝ≥0) : ℝ)*s^2/2 ≤ ((‖u‖₊^2*1 : ℝ≥0) : ℝ)*s^2/2
    have hCoef : ((c*1 : ℝ≥0) : ℝ) = u.re^2 := by
      rw [mul_one]
      rfl
    have hNorm : ((‖u‖₊^2*1 : ℝ≥0) : ℝ) = ‖u‖^2 := by simp
    rw [hCoef,hNorm]
    have hSq : u.re^2 ≤ ‖u‖^2 := by
      rw [← sq_abs u.re]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm u) _
    nlinarith only [mul_le_mul_of_nonneg_right hSq (sq_nonneg s)]
  exact ⟨hInd,hZ⟩

private theorem complexStar_realRowQuadraticForm {J : Type*} [Fintype J]
    (A : Matrix J J ℂ) (x : J → ℝ) :
    star (fun j => (x j : ℂ)) ⬝ᵥ (A *ᵥ (fun j => (x j : ℂ))) = realRowQuadraticForm A x := by
  unfold realRowQuadraticForm
  have h : star (fun j : J => (x j : ℂ)) = fun j => (x j : ℂ) := by ext j; simp
  rw [h]

private theorem integrable_integral_realRow_eq_trace {J : Type*} [Fintype J]
    [DecidableEq J] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hSub : HasSubgaussianMGF id 1 μ) (hSecond : (∫ x : ℝ, x^2 ∂μ) = 1) (A : Matrix J J ℂ) :
    let P := Measure.pi fun _ : J => μ
    Integrable (realRowQuadraticForm A) P ∧
      (∫ x, realRowQuadraticForm A x ∂P) = A.trace := by
  intro P
  let Z (j : J) (x : J → ℝ) : ℂ := x j
  obtain ⟨hInd,hZ⟩ := iIndepFun_complexSubgaussian_realRow (J := J) hSub
  change iIndepFun Z P at hInd
  change ∀ (j : J) (u : ℂ), HasSubgaussianMGF (fun x => (star u * Z j x).re) (‖u‖₊^2*1) P at hZ
  have hMom (j : J) : (∫ x, ‖Z j x‖^2 ∂P) = 1 := by
    simp only [Z,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [integral_comp_eval (μ := fun _ : J => μ) (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) μ)]
    exact hSecond
  obtain ⟨hInt,hMean⟩ := hInd.integral_star_dotProduct_mulVec_eq_sum_diag hZ A
  have hQ (x : J → ℝ) :
      star (fun j => Z j x) ⬝ᵥ (A *ᵥ (fun j => Z j x)) = realRowQuadraticForm A x :=
    complexStar_realRowQuadraticForm A x
  simp_rw [hQ,hMom,Complex.ofReal_one,mul_one] at hMean
  simp_rw [hQ] at hInt
  exact ⟨hInt,hMean⟩

/-- A frozen standard Gaussian row form is integrable with exact mean trace. -/
theorem integrable_integral_gaussianRow_eq_trace {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) :
    let P := Measure.pi fun _ : J => gaussianReal 0 1
    Integrable (realRowQuadraticForm A) P ∧
      (∫ x, realRowQuadraticForm A x ∂P) = A.trace :=
  integrable_integral_realRow_eq_trace (HasLaw.id (μ := gaussianReal 0 1)).hasSubgaussianMGF
    integral_sq_standardGaussian A

private theorem measureReal_realRow_quadraticTrace_deviation_le {J : Type*} [Fintype J]
    [DecidableEq J] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hSub : HasSubgaussianMGF id 1 μ) (hSecond : (∫ x : ℝ, x^2 ∂μ) = 1)
    (A : Matrix J J ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : J => μ).real
      {x | t < ‖realRowQuadraticForm A x - A.trace‖} ≤
        2*Real.exp (-(1/150528)*min (t^2/(∑ j, ∑ k, ‖A j k‖^2)) (t/‖A‖)) := by
  obtain ⟨hInd,hZ⟩ := iIndepFun_complexSubgaussian_realRow (J := J) hSub
  have hMean := (integrable_integral_realRow_eq_trace hSub hSecond A).2
  have h := hInd.measureReal_norm_star_dotProduct_mulVec_sub_integral_gt_le hZ A ht
  simp_rw [complexStar_realRowQuadraticForm,hMean] at h
  simpa only [NNReal.coe_one,one_pow,one_mul] using h

/-- The centered Gaussian quadratic form on a fixed complex matrix is
concentrated at its Hilbert-Schmidt and operator norm scales. -/
theorem measureReal_gaussianRow_quadraticTrace_deviation_le {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : J => gaussianReal 0 1).real
      {x | t < ‖realRowQuadraticForm A x - A.trace‖} ≤
        2*Real.exp (-(1/150528)*min (t^2/(∑ j, ∑ k, ‖A j k‖^2)) (t/‖A‖)) :=
  measureReal_realRow_quadraticTrace_deviation_le
    (HasLaw.id (μ := gaussianReal 0 1)).hasSubgaussianMGF integral_sq_standardGaussian A ht

private theorem measureReal_realRow_quadraticTrace_log_deviation_le {J : Type*} [Fintype J]
    [DecidableEq J] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hSub : HasSubgaussianMGF id 1 μ) (hSecond : (∫ x : ℝ, x^2 ∂μ) = 1)
    (A : Matrix J J ℂ) {L : ℝ} (hL : 1 ≤ L) :
    (Measure.pi fun _ : J => μ).real
      {x | 200000*L^2*Real.sqrt (∑ j, ∑ k, ‖A j k‖^2) <
        ‖realRowQuadraticForm A x - A.trace‖} ≤ 2*Real.exp (-L^2) := by
  by_cases h : A = 0
  · subst A
    simp [realRowQuadraticForm, (Real.exp_pos _).le]
  let B := Real.sqrt (∑ j, ∑ k, ‖A j k‖^2)
  let b := 200000*L^2
  have hB : 0 < B := (norm_pos_iff.mpr h).trans_le (norm_l2Op_le_sqrt_sum_norm_sq A)
  have hnorm : 0 < ‖A‖ := norm_pos_iff.mpr h
  have hsq : B^2 = (∑ j, ∑ k, ‖A j k‖^2) := Real.sq_sqrt (by positivity)
  have hb : 1 ≤ b := by
    have h := one_le_pow₀ hL (n := 2)
    dsimp [b]
    linarith
  have hmin : b ≤ min ((b*B)^2/(∑ j, ∑ k, ‖A j k‖^2)) (b*B/‖A‖) := by
    apply le_min
    · rw [← hsq,mul_pow,mul_div_cancel_right₀ _ (pow_pos hB _).ne']
      nlinarith only [hb,mul_nonneg (zero_le_one.trans hb) (sub_nonneg.mpr hb)]
    · exact (le_div_iff₀ hnorm).mpr
        (mul_le_mul_of_nonneg_left (norm_l2Op_le_sqrt_sum_norm_sq A) (zero_le_one.trans hb))
  refine (measureReal_realRow_quadraticTrace_deviation_le hSub hSecond A
    (mul_nonneg (zero_le_one.trans hb) hB.le)).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  dsimp only [b] at hmin
  nlinarith only [hmin,sq_nonneg L]

/-- A logarithmic tail bound uniform in the frozen complex matrix, without a
lower bound on its Frobenius norm. -/
theorem measureReal_gaussianRow_quadraticTrace_log_deviation_le {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) {L : ℝ} (hL : 1 ≤ L) :
    (Measure.pi fun _ : J => gaussianReal 0 1).real
      {x | 200000*L^2*Real.sqrt (∑ j, ∑ k, ‖A j k‖^2) <
        ‖realRowQuadraticForm A x - A.trace‖} ≤ 2*Real.exp (-L^2) :=
  measureReal_realRow_quadraticTrace_log_deviation_le
    (HasLaw.id (μ := gaussianReal 0 1)).hasSubgaussianMGF integral_sq_standardGaussian A hL

open TauCeti.Probability in
/-- The Rademacher quadratic form of a deterministic zero-diagonal complex matrix
has a logarithmic tail with the same Frobenius threshold as the Gaussian form. -/
theorem measureReal_rademacherRow_quadraticForm_log_deviation_le {J : Type*} [Fintype J]
    [DecidableEq J] (A : Matrix J J ℂ) (hA : ∀ j, A j j = 0) {L : ℝ} (hL : 1 ≤ L) :
    (Measure.pi fun _ : J => rademacherMeasure).real
      {x | 200000*L^2*Real.sqrt (∑ j, ∑ k, ‖A j k‖^2) <
        ‖realRowQuadraticForm A x‖} ≤ 2*Real.exp (-L^2) := by
  have hAtoms : ∀ᵐ x ∂rademacherMeasure, id x = 1 ∨ id x = -1 :=
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (Measure.map_id)
  have hRange : ∀ᵐ x ∂rademacherMeasure, id x ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [hAtoms] with x hx
    rcases hx with hx | hx <;> rw [hx] <;> norm_num
  have hSub : HasSubgaussianMGF id 1 rademacherMeasure :=
    (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_id.aemeasurable
      hRange integral_id_rademacherMeasure).mono (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)
  have hSecond : (∫ x : ℝ, x^2 ∂rademacherMeasure) = 1 := by
    rw [integral_rademacherMeasure]
    norm_num
  have hTrace : A.trace = 0 := by simp [Matrix.trace, Matrix.diag, hA]
  simpa only [hTrace, sub_zero] using
    measureReal_realRow_quadraticTrace_log_deviation_le hSub hSecond A hL

end LevyProbe
