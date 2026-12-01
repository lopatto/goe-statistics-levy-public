module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Gaussian.ShiftExpectationBounds

/-! Second-moment recentering and tilted bilinear bounds for the deformed recursion. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace LevyProbe

private theorem complex_norm_sub_sq_eq (x c : ℂ) :
    ‖x-c‖^2 = ‖x‖^2-2*(x*conj c).re+‖c‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- Subtracting the ensemble mean removes exactly its squared norm from the second moment. -/
theorem integral_norm_sq_sub_mean_eq_sub_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} (hX : MemLp X 2 μ) :
    (∫ w, ‖X w-(∫ v, X v ∂μ)‖^2 ∂μ) =
      (∫ w, ‖X w‖^2 ∂μ)-‖∫ v, X v ∂μ‖^2 := by
  let c := ∫ v, X v ∂μ
  let Y (w : Ω) := X w*conj c
  let Z (w : Ω) := (Y w).re
  have hXI : Integrable X μ := hX.integrable (by norm_num)
  have hX₂ : Integrable (fun w => ‖X w‖^2) μ := hX.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hYI : Integrable Y μ := hXI.mul_const _
  have hZI : Integrable Z μ := hYI.re
  have hZ : (∫ w, Z w ∂μ) = ‖c‖^2 := by
    change (∫ w, RCLike.re (Y w) ∂μ) = _
    rw [integral_re hYI]
    unfold Y
    rw [integral_mul_const]
    change (c*conj c).re = ‖c‖^2
    rw [Complex.sq_norm]
    simp [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  change (∫ w, ‖X w-c‖^2 ∂μ) = (∫ w, ‖X w‖^2 ∂μ)-‖c‖^2
  have hE (w : Ω) : ‖X w-c‖^2 = ‖X w‖^2-2*Z w+‖c‖^2 := complex_norm_sub_sq_eq _ _
  have hM : Integrable (fun w => ‖X w‖^2-2*Z w) μ := hX₂.sub (hZI.const_mul 2)
  simp_rw [hE]
  rw [integral_add hM (integrable_const _),integral_sub hX₂ (hZI.const_mul (2:ℝ)),
    integral_const_mul,hZ,integral_const,probReal_univ,one_smul]
  ring

/-- The mean-centered second moment is at most the second moment about any fixed reference. -/
theorem integral_norm_sq_sub_mean_le_sub_const
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} (hX : MemLp X 2 μ) (c : ℂ) :
    (∫ w, ‖X w-(∫ v, X v ∂μ)‖^2 ∂μ) ≤ ∫ w, ‖X w-c‖^2 ∂μ := by
  let Y (w : Ω) := X w-c
  have hY : MemLp Y 2 μ := hX.sub (memLp_const c)
  have hMean : (∫ w, Y w ∂μ) = (∫ w, X w ∂μ)-c := by
    unfold Y
    rw [integral_sub (hX.integrable (by norm_num)) (integrable_const _),integral_const,probReal_univ,one_smul]
  have h := integral_norm_sq_sub_mean_eq_sub_norm_sq hY
  have hEq (w : Ω) : Y w-(∫ v, Y v ∂μ) = X w-(∫ v, X v ∂μ) := by
    rw [hMean]
    dsimp only [Y]
    ring
  simp_rw [hEq] at h
  rw [h]
  exact sub_le_self _ (sq_nonneg _)

/-- A good-event error about a deterministic reference bounds the actual
centered second moment, with the global cap used on the complement. -/
theorem integral_norm_sq_sub_mean_le_of_good_event
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} (hX : Measurable X) (c : ℂ) {G : Set Ω} (hG : MeasurableSet G)
    {a b : ℝ} (hb : 0 ≤ b)
    (hGood : ∀ w ∈ G, ‖X w-c‖ ≤ a) (hGlobal : ∀ w, ‖X w-c‖ ≤ b) :
    (∫ w, ‖X w-(∫ v, X v ∂μ)‖^2 ∂μ) ≤ a^2+b^2*μ.real Gᶜ := by
  have hY : MemLp (fun w => X w-c) 2 μ := (memLp_const b).of_le
    (hX.sub_const c).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg hb]
      exact hGlobal w)
  have hX₂ : MemLp X 2 μ := by
    convert hY.add (memLp_const c) using 1
    funext w
    exact (sub_add_cancel (X w) c).symm
  refine (integral_norm_sq_sub_mean_le_sub_const hX₂ c).trans ?_
  exact integral_le_of_nonneg_of_good_event (μ := μ) ((hX.sub_const c).norm.pow_const 2)
    (fun w => sq_nonneg _) hG (sq_nonneg a)
    (fun w hw => pow_le_pow_left₀ (norm_nonneg _) (hGood w hw) 2)
    (fun w => pow_le_pow_left₀ (norm_nonneg _) (hGlobal w) 2)

/-- Cauchy–Schwarz for complex bilinear fluctuations under a bounded tilt. -/
theorem norm_integral_tilted_mul_le_sqrt_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W X Y : Ω → ℂ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {M : ℝ} (hM : 0 ≤ M) (hW : ∀ w, ‖W w‖ ≤ M) :
    ‖∫ w, W w*(X w*Y w) ∂μ‖ ≤
      M*Real.sqrt (∫ w, ‖X w‖^2 ∂μ)*Real.sqrt (∫ w, ‖Y w‖^2 ∂μ) := by
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hI : Integrable (fun w => ‖X w‖*‖Y w‖) μ := by
    simpa only [norm_mul] using (memLp_one_iff_integrable.1 (hX.fun_mul hY (r := 1))).norm
  have hH : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hXY := integral_mul_norm_le_Lp_mul_Lq hH
    (by simpa only [ENNReal.ofReal_ofNat] using hX)
    (by simpa only [ENNReal.ofReal_ofNat] using hY)
  have hSq (x : ℝ) : x^(2:ℝ) = x^2 := by rw [← Real.rpow_natCast, Nat.cast_ofNat]
  have hCauchy : (∫ w, ‖X w‖*‖Y w‖ ∂μ) ≤
      Real.sqrt (∫ w, ‖X w‖^2 ∂μ)*Real.sqrt (∫ w, ‖Y w‖^2 ∂μ) := by
    simpa only [hSq,← Real.sqrt_eq_rpow] using hXY
  calc
    _ ≤ ∫ w, M*(‖X w‖*‖Y w‖) ∂μ := by
      apply norm_integral_le_of_norm_le (hI.const_mul M)
      exact ae_of_all _ fun w => by
        rw [norm_mul,norm_mul]
        exact mul_le_mul_of_nonneg_right (hW w) (by positivity)
    _ ≤ _ := by
      rw [integral_const_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hCauchy hM

end LevyProbe
