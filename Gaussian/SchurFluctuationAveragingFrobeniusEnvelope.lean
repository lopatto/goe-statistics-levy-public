module

public import Gaussian.SchurFluctuationAveragingMixedMoments
public import Gaussian.SchurFluctuationAveragingMixed
import Comparison.ResolventHeight

/-! Ward's identity for arbitrary masked Gaussian Schur coefficients and a
global fallback on the complement of the good event. -/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

namespace LevyProbe

/-- An inverse-height bound for each entry of the zero-padded coefficient. -/
theorem norm_excludedSchurCoefficient_apply_le_inv_height {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (E η : ℝ) (hη : 0 < η)
    (j k : {j : Fin n // j ≠ i}) :
    ‖excludedSchurCoefficient y i S E η j k‖ ≤ η⁻¹ := by
  unfold excludedSchurCoefficient
  rw [Matrix.of_apply]
  split
  · rw [norm_zero]
    positivity
  · exact norm_resolventEntry_le_inv_height _ _ _ _ hη

/-- A global polynomial bound for the Frobenius norm, without any regularity
assumption or bound on the matrix entries. -/
theorem norm_excludedSchurCoefficient_le_size_div_height {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (E η : ℝ) (hη : 0 < η) :
    ‖excludedSchurCoefficient y i S E η‖ ≤ (n : ℝ)/η := by
  let J := {j : Fin n // j ≠ i}
  let A := excludedSchurCoefficient y i S E η
  have hN : (Fintype.card J : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Fintype.card_subtype_le (fun j : Fin n => j ≠ i)).trans_eq (Fintype.card_fin n)
  change ‖A‖ ≤ _
  simp only [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.rpow_two]
  calc
    _ ≤ Real.sqrt (∑ _j : J, ∑ _k : J, η⁻¹^2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_excludedSchurCoefficient_apply_le_inv_height y i S E η hη j k) 2)
    _ = (Fintype.card J : ℝ)/η := by
      have h : (∑ _j : J, ∑ _k : J, η⁻¹^2) = ((Fintype.card J : ℝ)/η)^2 := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [div_eq_mul_inv]
        ring
      rw [h,Real.sqrt_sq (by positivity)]
    _ ≤ _ := div_le_div_of_nonneg_right hN hη.le

/-- The global fallback for an arbitrary alternating difference. It is used
only on events with superpolynomially small failure probability. -/
theorem norm_alternatingSchurCoefficient_le_global {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S D : Finset (Fin n)) (E η : ℝ) (hη : 0 < η) :
    ‖alternatingSchurCoefficient y i S D E η‖ ≤
      (2 : ℝ)^D.card*((n : ℝ)/η) := by
  unfold alternatingSchurCoefficient
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _V ∈ D.powerset, (n : ℝ)/η := by
      refine Finset.sum_le_sum fun V _ => ?_
      rw [norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact norm_excludedSchurCoefficient_le_size_div_height y i (S ∪ V) E η hη
    _ = _ := by simp [nsmul_eq_mul,Finset.card_powerset]

/-- The Frobenius norm squared equals the imaginary active trace divided by
the spectral height, with the original matrix size normalization. -/
theorem norm_sq_excludedSchurCoefficient_eq_activeTrace {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (E η : ℝ) (hη : 0 < η) :
    ‖excludedSchurCoefficient y i S E η‖^2 =
      ((n : ℝ)/η)*(activeTraceResolvent y (insert i S) E η).im := by
  let J := {j : Fin n // j ≠ i}
  let A := excludedSchurCoefficient y i S E η
  have hCol (j : J) : (∑ k, ‖A k j‖^2) = (A j j).im/η := by
    by_cases hj : j.val ∈ S
    · simp [A,excludedSchurCoefficient,hj]
    · exact sum_norm_sq_excludedSchurCoefficient_column y i S j hj E η hη
  have hTrace : (∑ j, A j j) = activeTraceSum y (insert i S) E η := by
    let F (j : Fin n) := if j ∈ S then 0 else diagonalResolvent (zeroSites y (insert i S)) j E η
    have hF (j : J) : A j j = F j.val := by
      simp [A,F,excludedSchurCoefficient,diagonalResolvent]
    simp_rw [hF]
    have hUniv : (Finset.univ : Finset J) =
        (Finset.univ : Finset (Fin n)).subtype (fun j => j ≠ i) := by
      ext j
      simp
    rw [hUniv, Finset.sum_subtype_eq_sum_filter
      (s := Finset.univ) (p := fun j : Fin n => j ≠ i) F]
    unfold activeTraceSum
    simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst j
      simp
    · simp [F,hji]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  change ‖A‖^2 = _
  simp only [frobenius_norm_def,Real.rpow_two,← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (by positivity),Finset.sum_comm]
  simp_rw [hCol]
  rw [← Finset.sum_div,← Complex.im_sum,hTrace]
  unfold activeTraceResolvent
  rw [Complex.div_natCast_im]
  field_simp [hn.ne',hη.ne']

/-- On a weak trace neighborhood, the undifferenced masked coefficient has
the Ward scale `sqrt (n/η)` for every mask of bounded size. -/
theorem norm_excludedSchurCoefficient_le_of_trace_near {n : ℕ} (y : UpperEntries n)
    (i : Fin n) (S : Finset (Fin n)) (E η : ℝ) (hη : 0 < η)
    (hNη : 1 ≤ (n : ℝ)*η) (m : ℕ) (hm : (insert i S).card ≤ m)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (c₀ : ℂ) (hc₀ : c₀.im ≤ A)
    (hTrace : ‖traceResolvent y E η-c₀‖ ≤ R) :
    ‖excludedSchurCoefficient y i S E η‖ ≤
      Real.sqrt (((n : ℝ)/η)*(A+R+2*(m : ℝ))) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hNη₀ : 0 < (n : ℝ)*η := zero_lt_one.trans_le hNη
  have hDiff' : (activeTraceResolvent y (insert i S) E η-traceResolvent y E η).im ≤
      2*((insert i S).card : ℝ)/((n : ℝ)*η) := by
    refine (Complex.im_le_norm _).trans ?_
    rw [norm_sub_rev]
    exact norm_traceResolvent_sub_active_le hn y (insert i S) E η hη
  have hBound : 2*((insert i S).card : ℝ)/((n : ℝ)*η) ≤ 2*(m : ℝ) := by
    apply (div_le_iff₀ hNη₀).2
    have hCard : ((insert i S).card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hScale := mul_le_mul_of_nonneg_left hNη (by positivity : 0 ≤ 2*(m : ℝ))
    linarith only [hCard,hScale]
  have hUp := (Complex.im_le_norm (traceResolvent y E η-c₀)).trans hTrace
  rw [Complex.sub_im] at hUp hDiff'
  have hActive : (activeTraceResolvent y (insert i S) E η).im ≤ A+R+2*(m : ℝ) := by
    linarith only [hUp,hc₀,hDiff',hBound]
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
  rw [norm_sq_excludedSchurCoefficient_eq_activeTrace y i S E η hη]
  exact mul_le_mul_of_nonneg_left hActive (by positivity)

end LevyProbe
