module

public import Local.LambdaOneStep
public import EntryLaw.DenominatorGaussian

/-! Fixed-minor rates for the actual active index type, preserving the original scale. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Matrix

namespace LevyProbe

private theorem exp_log_tail_mono {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a*Real.exp (-L^2/a) ≤ b*Real.exp (-L^2/b) := by
  apply mul_le_mul hab _ (Real.exp_nonneg _) (ha.le.trans hab)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) ha hab

universe v

/-- `lambda1lambda2`, `lambda3`: the fixed real covariance estimates hold on the
actual active index type, with the dimension parameter in the tail left at the original size. -/
theorem eventually_active_fixedMinor_triple_tail {α ϖ ε K : ℝ}
    (hα : α ∈ Ioo 1 2) (p : Cutoffs α) (law : EntryLaw α)
    (hϖ₀ : 0 ≤ ϖ) (hϖ : ϖ < 1/2) (hϖν : ϖ < p.ν) (hε : 0 < ε) (hK : 0 < K) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop,
      ∀ η : ℝ, 0 < η → (N : ℝ)^(-ϖ) ≤ η → ∀ u < denominatorInductionDepth N,
      ∀ {J : Type v} [Fintype J] [DecidableEq J], Fintype.card J ≤ N →
        (N : ℝ)/2 ≤ (Fintype.card J : ℝ) →
      ∀ (A : Matrix J J ℝ), A.PosSemidef →
        (∀ j, A j j ≤ η⁻¹) →
        (∀ j, A j j ≤ (denominatorThreshold α N η (u+1))⁻¹) →
        ε*(N : ℝ) ≤ A.trace → A.trace ≤ K*(N : ℝ) →
        (∑ j, ∑ k, (A j k)^2) ≤ (N : ℝ)/η^2 →
      let s := denominatorThreshold α N η u
      let D := Matrix.diagonal (fun j => A j j)
      let removed := Measure.pi (fun _ : J => (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν))))
      let stable := Measure.pi (fun _ : J => law.joint.map (stableEntryValue α N))
      removed.real {x | η + x ⬝ᵥ (D *ᵥ x) < s} ≤ C*Real.exp (-(Real.log N)^2/C) ∧
        stable.real {x | η + x ⬝ᵥ (D *ᵥ x) < s} ≤ C*Real.exp (-(Real.log N)^2/C) ∧
        removed.real {x | η + x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-(Real.log N)^2/C) := by
  obtain ⟨C₁,hC₁,hDiag⟩ := eventually_diagonal_denominator_failure_le hα p law hϖ₀ hϖ hϖν hε hK.le
  obtain ⟨C₂,hC₂,hFull⟩ := eventually_correlated_denominator_failure_le hα p law hϖ₀ hϖ hϖν hε hK
  let C := max C₁ C₂
  refine ⟨C,hC₁.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hDiag,hFull] with N hDiag hFull
  intro η hη hFloor u hu J _ _ hSize hHalf A hPSD hDη hDS hTraceLo hTraceHi hWard s D removed stable
  let m := Fintype.card J
  let e : Fin m ≃ J := (Fintype.equivFin J).symm
  let B := A.submatrix e e
  let D' := Matrix.diagonal (fun j : Fin m => B j j)
  let rem := (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν)))
  let st := law.joint.map (stableEntryValue α N)
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure st :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stableEntryValue α N).aemeasurable).2 inferInstance
  have hf : Measurable (middlePart ((N : ℝ)^(-p.ν))) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  let _ : IsProbabilityMeasure rem :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hTrace : B.trace = A.trace := e.sum_comp (fun j => A j j)
  have hSq : (∑ j : Fin m, ∑ k : Fin m, (B j k)^2) = ∑ j : J, ∑ k : J, (A j k)^2 := by
    change (∑ j : Fin m, ∑ k : Fin m, (A (e j) (e k))^2) = _
    have hS (j : Fin m) : (∑ k : Fin m, (A (e j) (e k))^2) = ∑ k : J, (A (e j) k)^2 :=
      e.sum_comp (fun k => (A (e j) k)^2)
    simp_rw [hS]
    exact e.sum_comp (fun j => ∑ k : J, (A j k)^2)
  have hD : D' = D.submatrix e e := by
    ext j k
    simp [D', D, B, Matrix.diagonal_apply, e.injective.eq_iff]
  have hTL : ε*(N : ℝ) ≤ ∑ j : Fin m, B j j := by
    change ε*(N : ℝ) ≤ B.trace
    rwa [hTrace]
  have hTU : (∑ j : Fin m, B j j) ≤ K*(N : ℝ) := by
    change B.trace ≤ K*(N : ℝ)
    rwa [hTrace]
  have hd := hDiag η hη hFloor u hu m hSize (fun j : Fin m => B j j)
    (fun _ => hPSD.diag_nonneg) (fun j => hDη (e j)) (fun j => hDS (e j)) hTL hTU
  have hf := hFull η hη hFloor u hu m hSize hHalf (A := B) (hPSD.submatrix e)
    (fun j => hDS (e j)) (hTrace.symm ▸ hTraceLo) (hTrace.symm ▸ hTraceHi) (hSq.symm ▸ hWard)
  have hDr := measureReal_pi_quadratic_reindex e rem D η s
  have hDs := measureReal_pi_quadratic_reindex e st D η s
  have hF := measureReal_pi_quadratic_reindex e rem A η s
  rw [← hD] at hDr hDs
  change (Measure.pi fun _ : Fin m => rem).real {v | η + v ⬝ᵥ (D' *ᵥ v) < s} ≤ _ ∧
    (Measure.pi fun _ : Fin m => st).real {v | η + v ⬝ᵥ (D' *ᵥ v) < s} ≤ _ at hd
  change (Measure.pi fun _ : Fin m => rem).real {v | η + v ⬝ᵥ (B *ᵥ v) < s} ≤ _ at hf
  change (Measure.pi fun _ : Fin m => rem).real {v | η + v ⬝ᵥ (B *ᵥ v) < s} = _ at hF
  rw [hDr,hDs] at hd
  rw [hF] at hf
  have hC₁' := exp_log_tail_mono (L := Real.log N) hC₁ (show C₁ ≤ C from le_max_left _ _)
  have hC₂' := exp_log_tail_mono (L := Real.log N) hC₂ (show C₂ ≤ C from le_max_right _ _)
  exact ⟨hd.1.trans hC₁', hd.2.trans hC₁', hf.trans hC₂'⟩

end LevyProbe
