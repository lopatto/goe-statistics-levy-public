module

public import Gaussian.SchurFluctuationMoments
public import Gaussian.GOEDysonCoefficients
public import Gaussian.ShiftCauchySchwarz
import Gaussian.GOEConditioning

/-! An actual Gaussian perturbation has a polynomial first moment for
its entry displacement, uniformly in the deterministic start. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- The sum of actual entry displacements dominates every coordinate. -/
def deformedShiftEntryDisplacement {n : ℕ} (u w : UpperEntries n) : ℝ :=
  ∑ j : UpperIndex n, |w j-u j|

theorem deformedShiftEntryDisplacement_nonneg {n : ℕ} (u w : UpperEntries n) :
    0 ≤ deformedShiftEntryDisplacement u w := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_sub_entry_le_deformedShiftEntryDisplacement {n : ℕ}
    (u w : UpperEntries n) (j : UpperIndex n) : |w j-u j| ≤ deformedShiftEntryDisplacement u w :=
  Finset.single_le_sum (fun k _ => abs_nonneg (w k-u k)) (Finset.mem_univ j)

private theorem integral_abs_standardGaussian_le_one :
    (∫ x : ℝ, |x| ∂gaussianReal 0 1) ≤ 1 := by
  let μ := gaussianReal 0 (1:ℝ≥0)
  have hX : MemLp (fun x : ℝ => |x|) 2 μ := by
    simpa only [Real.norm_eq_abs,id_eq,ENNReal.coe_ofNat,μ] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) (2:ℝ≥0)).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x : ℝ => |x|) (g := fun _ => (1:ℝ))
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat] using hX) (memLp_const (1:ℝ))
  simpa only [μ,mul_one,Real.rpow_two,sq_abs,integral_sq_gaussianReal_zero_mean,NNReal.coe_one,
    one_pow,Real.one_rpow,integral_const,probReal_univ,one_smul] using h

/-- The total entry displacement under the actual law is integrable and
has a uniform bound sufficient for the very-high cutoff contour. -/
theorem integral_deformedShiftEntryDisplacement_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (deformedShiftEntryDisplacement u) (gaussianFrom u t) ∧
      (∫ w, deformedShiftEntryDisplacement u w ∂gaussianFrom u t) ≤ (n : ℝ)^2*Real.sqrt (2*t) := by
  let μ := gaussianFrom u t
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let g := gaussianFromStandardUpper u t
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have hI (j : UpperIndex n) : Integrable (fun w => |w j-u j|) μ :=
    (((memLp_gaussianFrom_coordinate u t j (by norm_num : (2:ℝ≥0∞) ≠ ∞)).sub
      (memLp_const (u j))).integrable (by norm_num)).abs
  have hB (j : UpperIndex n) : (∫ w, |w j-u j| ∂μ) ≤ Real.sqrt (2*t) := by
    let d := Real.sqrt t*((Real.sqrt n)⁻¹*(if j.val.1 = j.val.2 then Real.sqrt 2 else 1))
    have hd : 0 ≤ d := by unfold d; split_ifs <;> positivity
    have hForm (w : UpperEntries n) : |g w j-u j| = d*|w j| := by
      have he : g w j-u j = d*w j := by unfold g gaussianFromStandardUpper d; ring
      rw [he,abs_mul,abs_of_nonneg hd]
    have hMap : MeasurePreserving g P μ :=
      ⟨measurable_gaussianFromStandardUpper u t,map_gaussianFromStandardUpper u t⟩
    have hEval : MeasurePreserving (fun w : UpperEntries n => w j) P (gaussianReal 0 1) :=
      measurePreserving_eval _ j
    have hAbs := (hI j).aestronglyMeasurable
    rw [← hMap.map_eq] at hAbs
    rw [← hMap.map_eq,integral_map hMap.measurable.aemeasurable hAbs]
    simp_rw [hForm]
    rw [integral_const_mul]
    rw [← show (∫ x : ℝ, |x| ∂gaussianReal 0 1) = (∫ w, |w j| ∂P) by
      rw [← hEval.map_eq,integral_map hEval.measurable.aemeasurable continuous_abs.measurable.aestronglyMeasurable]]
    refine (mul_le_of_le_one_right hd integral_abs_standardGaussian_le_one).trans ?_
    have hRoot : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN)
    have hDiag : (if j.val.1 = j.val.2 then Real.sqrt 2 else 1) ≤ Real.sqrt 2 := by
      split_ifs
      · exact le_rfl
      · simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2)
    unfold d
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hRoot hDiag (by split_ifs <;> positivity)
      zero_le_one) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [one_mul,← Real.sqrt_mul ht,mul_comm t]
  have hCard : (Fintype.card (UpperIndex n) : ℝ) ≤ (n : ℝ)^2 := by
    rw [pow_two]
    have hc : Fintype.card (UpperIndex n) ≤ n*n := by
      simpa only [Fintype.card_prod,Fintype.card_fin] using
        (Fintype.card_subtype_le (fun j : Fin n × Fin n => j.1 ≤ j.2))
    exact_mod_cast hc
  refine ⟨integrable_finsetSum _ (fun j _ => hI j),?_⟩
  unfold deformedShiftEntryDisplacement
  rw [integral_finsetSum _ (fun j _ => hI j)]
  exact ((Finset.sum_le_sum fun j _ => hB j).trans_eq (by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])).trans
    (mul_le_mul_of_nonneg_right hCard (Real.sqrt_nonneg _))

end LevyProbe
