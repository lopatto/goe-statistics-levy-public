module

public import Gaussian.DeformedRowConcentration
import EntryLaw.RemovalLaplace

/-! The exact Schur error and its bound in the diagonal deformation basis. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators

namespace LevyProbe

/-- The true minor trace is the active trace with the original normalization. -/
theorem normalizedMinorResolventTrace_eq_activeTrace {n : ℕ} (y : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : η ≠ 0) :
    normalizedMinorResolventTrace y i E η = activeTraceResolvent y {i} E η := by
  unfold normalizedMinorResolventTrace activeTraceResolvent Matrix.trace activeTraceSum
  congr 1
  let J := {a : Fin n // a ≠ i}
  have hu : (Finset.univ : Finset J) =
      (Finset.univ : Finset (Fin n)).subtype (fun j => j ≠ i) :=
    (Finset.subtype_univ (fun j : Fin n => j ≠ i)).symm
  simp_rw [Matrix.diag_apply,minorResolvent_apply_eq_padded y i _ _ E η hη]
  rw [hu, Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j : Fin n => j ≠ i)
    (fun j => resolventEntry (zeroSites y {i}) j j E η)]
  simp only [Finset.mem_singleton,diagonalResolvent]

/-- Error in the diagonal Schur denominator after inserting the full normalized trace. -/
def deformedDiagonalSchurError {n : ℕ} (u y : UpperEntries n) (s : ℝ) (i : Fin n) (E η : ℝ) : ℂ :=
  ((symmetricFill y i i-symmetricFill u i i : ℝ) : ℂ) -
    (realRowQuadraticForm (minorResolvent y i E η) (fun j => symmetricFill y i j) -
      (s : ℂ)*normalizedMinorResolventTrace y i E η) +
    (s : ℂ)*(traceResolvent y E η-normalizedMinorResolventTrace y i E η)

/-- The diagonal-basis Gaussian Schur complement has the exact full-trace form. -/
theorem inv_diagonalResolvent_eq_fullTrace_add_deformedError {n : ℕ}
    (u y : UpperEntries n) (s : ℝ) (i : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    (diagonalResolvent y i E η)⁻¹ = (symmetricFill u i i : ℂ)-((E : ℂ)+(η : ℂ)*Complex.I) -
      (s : ℂ)*traceResolvent y E η + deformedDiagonalSchurError u y s i E η := by
  let J := {a : Fin n // a ≠ i}
  have hSymm (j : Fin n) : symmetricFill y i j = symmetricFill y j i := by
    simp [symmetricFill,min_comm,max_comm]
  have hQuad : realRowQuadraticForm (minorResolvent y i E η) (fun j => symmetricFill y i j) =
      ∑ j : J, ∑ k : J, complexifiedMatrix y i j * minorResolvent y i E η j k * complexifiedMatrix y k i := by
    simp only [realRowQuadraticForm,Matrix.mulVec,dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    change (symmetricFill y i j : ℂ)*(minorResolvent y i E η j k*(symmetricFill y i k : ℂ)) =
      (symmetricFill y i j : ℂ)*minorResolvent y i E η j k*(symmetricFill y k i : ℂ)
    rw [hSymm k,mul_assoc]
  rw [inv_diagonalResolvent_eq_sum_minor y i E η hη,← hQuad]
  change (symmetricFill y i i : ℂ) - _ - _ = _
  unfold deformedDiagonalSchurError
  push_cast
  ring

/-- A standard-coordinate Gaussian diagonal bound at the exact larger GOE variance. -/
theorem measureReal_gaussianFrom_diagonalIncrement_le {n : ℕ} (u : UpperEntries n)
    {s : ℝ} (hs : 0 < s) (i : Fin n) {L : ℝ} (hL : 0 ≤ L) :
    (gaussianFrom u s).real {y | (2*L)*(Real.sqrt s*(Real.sqrt n)⁻¹*Real.sqrt 2) <
      |symmetricFill y i i-symmetricFill u i i|} ≤ 2*Real.exp (-L^2) := by
  let d := Real.sqrt s*(Real.sqrt n)⁻¹*Real.sqrt 2
  let g := gaussianFromStandardUpper u s
  let P := Measure.pi fun _ : UpperIndex n => gaussianReal 0 1
  let a := rowUpperIndex i i
  let S : Set ℝ := {x | 2*L < |x|}
  let T : Set (UpperEntries n) := {y | (2*L)*d < |symmetricFill y i i-symmetricFill u i i|}
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hd : 0 < d := by unfold d; positivity
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hT : MeasurableSet T := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_pi_apply a).sub_const _))
  have he (v : UpperEntries n) : symmetricFill (g v) i i-symmetricFill u i i = d*v a := by
    have h : a.val.1 = a.val.2 := by simp [a,rowUpperIndex]
    change g v a - u a = _
    simp only [g,gaussianFromStandardUpper,h,ite_eq_left,add_sub_cancel_left]
    unfold d
    ring
  have hpre : g ⁻¹' T = (Function.eval a) ⁻¹' S := by
    ext v
    change (2*L)*d < |symmetricFill (g v) i i-symmetricFill u i i| ↔ 2*L < |v a|
    rw [he,abs_mul,abs_of_pos hd,mul_comm (2*L) d,mul_lt_mul_iff_right₀ hd]
  change (gaussianFrom u s).real T ≤ _
  rw [← map_gaussianFromStandardUpper, map_measureReal_apply (measurable_gaussianFromStandardUpper _ _) hT,hpre]
  have hm : MeasurePreserving (Function.eval a : UpperEntries n → ℝ) P (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : UpperIndex n => gaussianReal 0 1) a
  change P.real ((Function.eval a) ⁻¹' S) ≤ _
  rw [← map_measureReal_apply hm.measurable hS,hm.map_eq]
  have ht := gaussianReal_abs_tail_le 1 (show 0 ≤ 2*L by positivity)
  rw [NNReal.coe_one,Real.sqrt_one,mul_one] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  nlinarith only [sq_nonneg L]

/-- The Gaussian diagonal Schur error is controlled by the pivot fluctuation,
the conditional quadratic error, and the deterministic active trace difference. -/
theorem measureReal_gaussianFrom_deformedDiagonalSchurError_le {n : ℕ}
    (u : UpperEntries n) (hu : ∀ i j : Fin n, i ≠ j → symmetricFill u i j = 0)
    (i : Fin n) {s : ℝ} (hs : 0 < s) (E η : ℝ) (hη : 0 < η) (L : ℝ) (hL : 1 ≤ L) :
    (gaussianFrom u s).real {y |
      (2*L)*(Real.sqrt s*(Real.sqrt n)⁻¹*Real.sqrt 2) +
        200000*L^2*s*Real.sqrt ((normalizedMinorResolventTrace y i E η).im/((n : ℝ)*η)) +
        2*s/((n : ℝ)*η) < ‖deformedDiagonalSchurError u y s i E η‖} ≤ 4*Real.exp (-L^2) := by
  let P := gaussianFrom u s
  let D := (2*L)*(Real.sqrt s*(Real.sqrt n)⁻¹*Real.sqrt 2)
  let m (y : UpperEntries n) := normalizedMinorResolventTrace y i E η
  let t (y : UpperEntries n) := 200000*L^2*s*Real.sqrt ((m y).im/((n : ℝ)*η))
  let A (y : UpperEntries n) := minorResolvent y i E η
  let f (y : UpperEntries n) := realRowQuadraticForm (A y) (fun j => symmetricFill y i j)
  let U := {y : UpperEntries n | D < |symmetricFill y i i-symmetricFill u i i|}
  let V := {y : UpperEntries n | t y < ‖f y-(s : ℂ)*m y‖}
  let _ : IsProbabilityMeasure P := by
    unfold P
    rw [← map_gaussianFromStandardUpper]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_gaussianFromStandardUpper u s).aemeasurable).2 inferInstance
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hSub : {y | D+t y+2*s/((n : ℝ)*η) < ‖deformedDiagonalSchurError u y s i E η‖} ⊆ U ∪ V := by
    intro y hy
    by_contra h
    have hU : |symmetricFill y i i-symmetricFill u i i| ≤ D := le_of_not_gt (fun h' => h (Or.inl h'))
    have hV : ‖f y-(s : ℂ)*m y‖ ≤ t y := le_of_not_gt (fun h' => h (Or.inr h'))
    have hRank : ‖(s : ℂ)*(traceResolvent y E η-m y)‖ ≤ 2*s/((n : ℝ)*η) := by
      have h := norm_traceResolvent_sub_active_le hn y {i} E η hη
      simp only [Finset.card_singleton,Nat.cast_one,mul_one] at h
      rw [norm_mul,Complex.norm_of_nonneg hs.le,show m y = activeTraceResolvent y {i} E η from
        normalizedMinorResolventTrace_eq_activeTrace y i E η hη.ne']
      exact (mul_le_mul_of_nonneg_left h hs.le).trans_eq (by ring)
    have he : ‖deformedDiagonalSchurError u y s i E η‖ ≤ D+t y+2*s/((n : ℝ)*η) := by
      unfold deformedDiagonalSchurError
      change ‖((symmetricFill y i i-symmetricFill u i i : ℝ) : ℂ) -
        (f y-(s : ℂ)*m y) + (s : ℂ)*(traceResolvent y E η-m y)‖ ≤ _
      refine (norm_add_le _ _).trans (add_le_add ?_ hRank)
      refine (norm_sub_le _ _).trans (add_le_add ?_ hV)
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hU
    exact (not_lt_of_ge he) hy
  have hU := measureReal_gaussianFrom_diagonalIncrement_le u hs i (zero_le_one.trans hL)
  have hV := measureReal_gaussianFrom_minorRow_ward_deviation_le u hu i hs E η hη L hL
  exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hU hV).trans_eq (by ring)))

end LevyProbe
