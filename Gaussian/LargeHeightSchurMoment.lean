module

public import Gaussian.SchurFluctuationAveragingError
import Gaussian.SchurFluctuationAveragingTrace
import Gaussian.GOEConditioning
import Gaussian.SchurFluctuationAveragingResponse

/-! Second moments of each actual Schur error in the stable height region. -/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace LevyProbe

/-- At heights satisfying `s ≤ η²/2` each actual diagonal Schur error
has mean square at most a fixed multiple of the variance of one entry. -/
theorem integral_norm_sq_deformedDiagonalSchurError_le_largeHeight {n : ℕ}
    (u : UpperEntries n) (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hsη : s ≤ η^2/2) (i : Fin n) :
    (∫ y, ‖deformedDiagonalSchurError u y s i E η‖^2 ∂(gaussianFrom u s)) ≤
      15*s/(n : ℝ) := by
  let μ := gaussianFrom u s
  let D := fun y => gaussianDiagonalIncrement u y i
  let Z := fun y => gaussianSchurFluctuation y s i ∅ E η
  let R := 2*s/((n : ℝ)*η)
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hd : MemLp D 2 μ :=
    (memLp_gaussianFrom_coordinate u s (rowUpperIndex i i) (by norm_num)).sub
      (memLp_const (symmetricFill u i i))
  have hz : MemLp Z 2 μ := memLp_gaussianSchurFluctuation u s i ∅ E η hη
  have hD : (∫ y, ‖D y‖^2 ∂μ) = 2*s/(n : ℝ) := by
    simp only [D,μ,Real.norm_eq_abs,sq_abs]
    simp only [pow_two,integral_mul_gaussianDiagonalIncrement u hs i i,ite_true]
  have hw (y : UpperEntries n) :
      ‖(minorResolvent y i E η).trace.im/η‖ ≤ (n : ℝ)/η^2 := by
    let m := normalizedMinorResolventTrace y i E η
    have he : (minorResolvent y i E η).trace.im = (n : ℝ)*m.im := by
      unfold m normalizedMinorResolventTrace
      rw [← Complex.ofReal_natCast,Complex.div_ofReal_im]
      field_simp [hN.ne']
    rw [he,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hη,abs_of_pos hN]
    have hi := (Complex.abs_im_le_norm m).trans
      (norm_normalizedMinorResolventTrace_le_inv_height y i E η hη)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi hN.le) hη.le).trans_eq (by ring)
  have hwint :
      (∫ y, (minorResolvent y i E η).trace.im/η ∂μ) ≤ (n : ℝ)/η^2 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hw))
  have hRatio : s/η^2 ≤ 1/2 := (div_le_iff₀ (sq_pos_of_pos hη)).2 (by linarith)
  have hZ : (∫ y, ‖Z y‖^2 ∂μ) ≤ s/(n : ℝ) := by
    unfold Z μ
    rw [integral_norm_sq_gaussianSchurFluctuation_eq_minorWard u hDiag hs i E η hη]
    calc
      _ ≤ 2*(s/(n : ℝ))^2*((n : ℝ)/η^2) :=
        mul_le_mul_of_nonneg_left hwint (by positivity)
      _ = (2*(s/η^2))*(s/(n : ℝ)) := by field_simp [hN.ne'] <;> ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hRatio (show (0 : ℝ) ≤ 2 by norm_num)
        exact (mul_le_mul_of_nonneg_right h (div_nonneg hs hN.le)).trans_eq (by ring)
  have hRsq : R^2 ≤ 2*s/(n : ℝ) := by
    have hRatio' : 2*(s/η^2) ≤ 1 := by linarith
    have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN₁
    calc
      _ = (2*s/(n : ℝ))*(2*(s/η^2))*((n : ℝ)⁻¹) := by unfold R; ring
      _ ≤ (2*s/(n : ℝ))*1*1 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hRatio' (by positivity)
        · exact hinv
        · positivity
        · positivity
      _ = _ := by ring
  have hBound (y : UpperEntries n) :
      ‖deformedDiagonalSchurError u y s i E η‖^2 ≤ 3*(‖D y‖^2+‖Z y‖^2+R^2) := by
    have hE : ‖deformedDiagonalSchurError u y s i E η‖ ≤ ‖D y‖+‖Z y‖+R := by
      rw [deformedDiagonalSchurError_eq_fluctuation u y s i E η hη.ne']
      have hR := norm_gaussianSchurRankCorrection_le hn y hs i E η hη
      change ‖(D y : ℂ)-Z y+gaussianSchurRankCorrection y s i E η‖ ≤ _
      exact (norm_add_le _ _).trans (add_le_add
        (by simpa only [Complex.norm_real] using norm_sub_le (D y : ℂ) (Z y)) hR)
    refine (pow_le_pow_left₀ (norm_nonneg _) hE 2).trans ?_
    nlinarith only [sq_nonneg (‖D y‖-‖Z y‖),sq_nonneg (‖D y‖-R),sq_nonneg (‖Z y‖-R)]
  have hd' := hd.integrable_norm_pow'
  have hz' := hz.integrable_norm_pow'
  have hc : Integrable (fun _ : UpperEntries n => R^2) μ := integrable_const _
  have h := integral_mono_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun y => sq_nonneg ‖deformedDiagonalSchurError u y s i E η‖)
    (((hd'.add hz').add hc).const_mul 3) (Filter.Eventually.of_forall hBound)
  simp only [Pi.add_apply] at h
  refine h.trans ?_
  rw [integral_const_mul]
  have hsum : (∫ y, ‖D y‖^2+‖Z y‖^2+R^2 ∂μ) =
      ((∫ y, ‖D y‖^2 ∂μ)+(∫ y, ‖Z y‖^2 ∂μ))+(∫ _y, R^2 ∂μ) := by
    exact (integral_add (hd'.add hz') hc).trans
      (congrArg (fun q : ℝ => q+(∫ _y, R^2 ∂μ)) (integral_add hd' hz'))
  rw [hsum,hD]
  simp only [integral_const,probReal_univ,one_smul]
  calc
    _ ≤ 3*(2*s/(n : ℝ)+s/(n : ℝ)+2*s/(n : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hZ) hRsq) (by norm_num)
    _ = _ := by ring

end LevyProbe
