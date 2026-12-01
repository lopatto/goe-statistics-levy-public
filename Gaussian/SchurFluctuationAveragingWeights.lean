module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-! Second moments of deterministic weighted sums with controlled covariances. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

namespace LevyProbe

private theorem conj_mul_self_eq_sq_norm (z : ℂ) :
    star z * z = ((‖z‖^2 : ℝ) : ℂ) :=
  by simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.conj_mul' z

/-- The exact second-moment expansion for a deterministic weighted complex sum. -/
theorem ofReal_integral_norm_sq_weightedSum_eq {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (X : ι → Ω → ℂ) (w : ι → ℂ) (hX : ∀ i, MemLp (X i) 2 μ) :
    ((∫ ω, ‖∑ i, w i * X i ω‖^2 ∂μ : ℝ) : ℂ) =
      ∑ i, ∑ j, (star (w i) * w j) * (∫ ω, star (X i ω) * X j ω ∂μ) := by
  let _ : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  let Y (i : ι) (ω : Ω) := w i * X i ω
  have hY (i : ι) : MemLp (Y i) 2 μ := (hX i).const_mul _
  have hInt (i j : ι) : Integrable (fun ω => star (Y i ω) * Y j ω) μ :=
    memLp_one_iff_integrable.1 ((hY i).star.fun_mul (hY j))
  change ((∫ ω, ‖∑ i, Y i ω‖^2 ∂μ : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [← conj_mul_self_eq_sq_norm, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hInt i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  change star (w i * X i ω) * (w j * X j ω) =
    (star (w i) * w j) * (star (X i ω) * X j ω)
  rw [star_mul]
  ring

/-- For `universalityperturbation2`, bound the second moment of a weighted sum
by a diagonal moment cap and an off-diagonal covariance cap. -/
theorem integral_norm_sq_weightedSum_le {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    (X : ι → Ω → ℂ) (w : ι → ℂ) (hX : ∀ i, MemLp (X i) 2 μ)
    {V C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ i, (∫ ω, ‖X i ω‖^2 ∂μ) ≤ V)
    (hOff : ∀ i j, i ≠ j → ‖∫ ω, star (X i ω) * X j ω ∂μ‖ ≤ C) :
    (∫ ω, ‖∑ i, w i * X i ω‖^2 ∂μ) ≤
      V * (∑ i, ‖w i‖^2) + C * (∑ i, ‖w i‖)^2 := by
  let K (i j : ι) := ∫ ω, star (X i ω) * X j ω ∂μ
  have hRe := congrArg Complex.re (ofReal_integral_norm_sq_weightedSum_eq μ X w hX)
  simp only [Complex.ofReal_re, Complex.re_sum] at hRe
  change _ = ∑ i, ∑ j, ((star (w i) * w j) * K i j).re at hRe
  rw [hRe]
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then V * ‖w i‖^2 else 0) +
        C * ‖w i‖ * ‖w j‖) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        have hKi : K i i = ((∫ ω, ‖X i ω‖^2 ∂μ : ℝ) : ℂ) := by
          unfold K
          simp_rw [conj_mul_self_eq_sq_norm, integral_complex_ofReal]
        rw [hKi, conj_mul_self_eq_sq_norm, ← Complex.ofReal_mul, Complex.ofReal_re, ite_eq_left rfl]
        exact (mul_le_mul_of_nonneg_left (hD i) (sq_nonneg _)).trans
          (by rw [mul_comm V]; exact le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hij, zero_add]
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_star]
        calc
          _ ≤ (‖w i‖ * ‖w j‖) * C :=
            mul_le_mul_of_nonneg_left (hOff i j hij) (by positivity)
          _ = _ := by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp_rw [mul_assoc C, ← Finset.mul_sum, ← Finset.sum_mul]
      ring

end LevyProbe
