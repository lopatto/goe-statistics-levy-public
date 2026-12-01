module

public import Local.BulkStableRowMoment
public import Mathlib.Probability.Moments.Variance

/-! Expected Gaussian fluctuations of the stable-row input. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real

namespace LevyProbe

private theorem integral_abs_weighted_sum_le {J : Type*} [Fintype J] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : MemLp f 2 μ)
    (hMean : ∫ x, f x ∂μ = 0) (a : J → ℝ) :
    (∫ x : J → ℝ, |∑ j, a j * f (x j)| ∂(Measure.pi fun _ => μ)) ≤
      Real.sqrt (variance f μ * ∑ j, (a j)^2) := by
  let P := Measure.pi fun _ : J => μ
  let F (j : J) (x : ℝ) := a j * f x
  let W : (J → ℝ) → ℝ := ∑ j, fun x => F j (x j)
  have hF (j : J) : MemLp (F j) 2 μ := hf.const_mul (a j)
  have hCoord (j : J) : MemLp (fun x : J → ℝ => F j (x j)) 2 P :=
    (hF j).comp_measurePreserving (measurePreserving_eval (fun _ => μ) j)
  have hW : MemLp W 2 P := memLp_finsetSum' Finset.univ fun j _ => hCoord j
  have hExp : (∫ x, W x ∂P) = 0 := by
    simp only [W, Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _ => (hCoord j).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro j _
    change (∫ x, F j (x j) ∂P) = 0
    rw [integral_comp_eval (μ := fun _ : J => μ) (hF j).aestronglyMeasurable]
    unfold F
    rw [integral_const_mul, hMean, mul_zero]
  have hVar : variance W P = variance f μ * ∑ j, (a j)^2 := by
    have hVar := variance_sum_pi (μ := fun _ : J => μ) hF
    change variance W P = ∑ j, variance (F j) μ at hVar
    rw [hVar,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold F; rw [variance_const_mul,mul_comm]
  have hNorm := variance_nonneg (fun x => ‖W x‖) P
  rw [variance_eq_sub hW.norm] at hNorm
  have hSq : (∫ x, ‖W x‖^2 ∂P) = variance W P := by
    rw [variance_of_integral_eq_zero hW.aemeasurable hExp]
    simp_rw [Real.norm_eq_abs,sq_abs]
  change 0 ≤ (∫ x, ‖W x‖^2 ∂P) - (∫ x, ‖W x‖ ∂P)^2 at hNorm
  rw [hSq,hVar] at hNorm
  apply Real.le_sqrt_of_sq_le
  simpa only [P,W,F,Finset.sum_apply,Real.norm_eq_abs] using sub_nonneg.mp hNorm

private theorem integral_norm_weighted_sum_le {J : Type*} [Fintype J] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : MemLp f 2 μ) (hMean : ∫ x, f x ∂μ = 0)
    (a : J → ℂ) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ j, ‖a j‖ ≤ B) :
    (∫ x : J → ℝ, ‖∑ j, a j * (f (x j) : ℂ)‖ ∂(Measure.pi fun _ => μ)) ≤
      2*Real.sqrt (variance f μ)*Real.sqrt (Fintype.card J)*B := by
  let P := Measure.pi fun _ : J => μ
  let W (x : J → ℝ) := ∑ j, a j * (f (x j) : ℂ)
  let Wr (x : J → ℝ) := ∑ j, (a j).re * f (x j)
  let Wi (x : J → ℝ) := ∑ j, (a j).im * f (x j)
  have hF (j : J) : Integrable (fun x : J → ℝ => f (x j)) P :=
    (hf.comp_measurePreserving (measurePreserving_eval (fun _ => μ) j)).integrable (by norm_num)
  have hr : Integrable Wr P := integrable_finsetSum _ fun j _ => (hF j).const_mul _
  have hi : Integrable Wi P := integrable_finsetSum _ fun j _ => (hF j).const_mul _
  have hW : Integrable W P := integrable_finsetSum _ fun j _ => (hF j).ofReal.const_mul _
  have hCoord (a' : J → ℝ) (h : ∀ j, |a' j| ≤ B) :
      (∫ x : J → ℝ, |∑ j, a' j * f (x j)| ∂P) ≤
        Real.sqrt (variance f μ)*Real.sqrt (Fintype.card J)*B := by
    refine (integral_abs_weighted_sum_le hf hMean a').trans ?_
    have hSq : (∑ j, (a' j)^2) ≤ (Fintype.card J : ℝ)*B^2 := by
      calc
        _ ≤ ∑ _j : J, B^2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs (a' j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
        _ = _ := by simp [nsmul_eq_mul]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hSq (variance_nonneg _ _))).trans_eq ?_
    rw [Real.sqrt_mul (variance_nonneg _ _), Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]
    ring
  have hre (x : J → ℝ) : (W x).re = Wr x := by
    simp [W, Wr, Complex.re_sum, Complex.mul_re]
  have him (x : J → ℝ) : (W x).im = Wi x := by
    simp [W, Wi, Complex.im_sum, Complex.mul_im]
  change (∫ x, ‖W x‖ ∂P) ≤ _
  calc
    _ ≤ ∫ x, |Wr x| + |Wi x| ∂P :=
      integral_mono hW.norm (hr.abs.add hi.abs) fun x => by
        rw [← hre x, ← him x]
        exact Complex.norm_le_abs_re_add_abs_im (W x)
    _ = (∫ x, |Wr x| ∂P) + ∫ x, |Wi x| ∂P := integral_add hr.abs hi.abs
    _ ≤ _ := by
      have h₁ := hCoord (fun j => (a j).re) (fun j => (Complex.abs_re_le_norm (a j)).trans (ha j))
      have h₂ := hCoord (fun j => (a j).im) (fun j => (Complex.abs_im_le_norm (a j)).trans (ha j))
      change (∫ x, |Wr x| ∂P) ≤ _ at h₁
      change (∫ x, |Wi x| ∂P) ≤ _ at h₂
      linarith only [h₁,h₂]

private theorem gaussian_abs_rpow_integrable {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ => |x|^α) (gaussianReal 0 1) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_abs_rpow_standardGaussian_eq hα]
  exact (div_pos (Real.Gamma_pos_of_pos hα)
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith)))).ne'

private theorem gaussian_abs_rpow_memLp {α : ℝ} (hα : 0 < α) :
    MemLp (fun x : ℝ => |x|^α) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (gaussian_abs_rpow_integrable hα).aestronglyMeasurable).2
  have h := gaussian_abs_rpow_integrable (show 0 < α*2 by positivity)
  simpa only [Real.rpow_mul (abs_nonneg _), Real.rpow_two] using h

/-- `xigamma`: Gaussian weights around their minor average contribute no more
than the square-root size scale, uniformly over every choice of the minor. -/
theorem integral_norm_stableRowLaplaceInput_sub_average_le {α : ℝ} (hα : α ∈ Ioo 0 2) :
    ∃ C > 0, ∀ {J : Type} [Fintype J] {n : ℕ}, 0 < n → Fintype.card J ≤ n →
      ∀ (A : J → ℂ) {B : ℝ}, 0 ≤ B → (∀ j, ‖A j^((α/2 : ℝ) : ℂ)‖ ≤ B) →
      (∫ g : J → ℝ,
        ‖stableRowLaplaceInput α (stableScale α) n A g -
          (∑ j, A j^((α/2 : ℝ) : ℂ))/(n : ℂ)‖ ∂(Measure.pi fun _ => gaussianReal 0 1)) ≤
          C*B/Real.sqrt n := by
  let μ := gaussianReal 0 1
  let c := ∫ x : ℝ, |x|^α ∂μ
  let f (x : ℝ) := c⁻¹*|x|^α-1
  have hc : 0 < c := by
    unfold c μ
    rw [integral_abs_rpow_standardGaussian_eq hα.1]
    exact div_pos (Real.Gamma_pos_of_pos hα.1)
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith [hα.1])))
  have hF : MemLp f 2 μ := ((gaussian_abs_rpow_memLp hα.1).const_mul c⁻¹).sub (memLp_const 1)
  have hExp : ∫ x, f x ∂μ = 0 := by
    have hOne : μ.real (Set.univ : Set ℝ) = 1 := by simp [Measure.real,μ]
    unfold f
    rw [integral_sub ((gaussian_abs_rpow_integrable hα.1).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, hOne, one_smul, inv_mul_cancel₀ hc.ne', sub_self]
  let C := 1+2*Real.sqrt (variance f μ)
  have hC : 0 < C := by positivity
  refine ⟨C, hC,?_⟩
  intro J _ n hn hCard A B hB hAB
  let a (j : J) := A j ^ ((α/2 : ℝ) : ℂ)/(n : ℂ)
  let P := Measure.pi fun _ : J => μ
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  have hNorm (j : J) : ‖a j‖ ≤ B/(n : ℝ) := by
    unfold a
    rw [norm_div, hnC, Complex.norm_of_nonneg hnR.le]
    exact div_le_div_of_nonneg_right (hAB j) hnR.le
  have hEq (g : J → ℝ) : stableRowLaplaceInput α (stableScale α) n A g -
        (∑ j, A j^((α/2 : ℝ) : ℂ))/(n : ℂ) = ∑ j, a j * (f (g j) : ℂ) := by
    rw [stableRowLaplaceInput_eq_gaussian_average hα hn, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold a f
    rw [hnC]
    push_cast
    rw [mul_inv_rev]
    ring
  simp_rw [hEq]
  refine (integral_norm_weighted_sum_le hF hExp a (div_nonneg hB hnR.le) hNorm).trans ?_
  have hSq : Real.sqrt (Fintype.card J) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hCard)
  calc
    _ ≤ 2*Real.sqrt (variance f μ)*Real.sqrt n*(B/(n : ℝ)) := by gcongr
    _ = (2*Real.sqrt (variance f μ))*B/Real.sqrt n := by
      have hRn := Real.sqrt_pos.mpr hnR
      apply (eq_div_iff hRn.ne').2
      calc
        _ = 2*Real.sqrt (variance f μ)*B*(Real.sqrt (n : ℝ))^2/(n : ℝ) := by ring
        _ = _ := by rw [Real.sq_sqrt hnR.le]; field_simp [hnR.ne']
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hB

end LevyProbe
