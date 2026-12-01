module

public import EntryLaw.TruncatedMoments
public import EntryLaw.CategoryLaws
public import EntryLaw.RemovalCutoff

/-! Scalar truncation and the diagonal tail in the off-diagonal cavity estimate. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LevyProbe

@[fun_prop]
theorem measurable_smallPart_entryLaw (s : ℝ) : Measurable (smallPart s) := by
  unfold smallPart
  exact Measurable.ite (measurableSet_belowCutoff s) measurable_id measurable_const

/-- A strictly truncated symmetric entry remains centered and its square has
the tail-integrated bound. The strict cutoff allows atoms at the threshold. -/
theorem smallPart_map_centered_moments {α C₀ s : ℝ} (hα : α ∈ Ioo 0 2)
    (hC : 0 < C₀) (hs : 0 < s) {N : ℕ} (hN : 0 < N)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hSym : μ.map Neg.neg = μ)
    (hTail : ∀ u : ℝ, 0 < u → μ.real {x | u ≤ |x|} ≤ C₀ / ((N : ℝ)*u^α + 1)) :
    let ν := μ.map (smallPart s)
    (∀ᵐ x ∂ν, |x| ≤ s) ∧
      Integrable (fun x : ℝ => x) ν ∧ (∫ x : ℝ, x ∂ν) = 0 ∧
      Integrable (fun x : ℝ => x^2) ν ∧
      (∫ x : ℝ, x^2 ∂ν) ≤ (C₀ / (1-α/2)) / (N : ℝ) * s^(2-α) := by
  let ν := μ.map (smallPart s)
  have hM : Measurable (smallPart s) := measurable_smallPart_entryLaw s
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hCut (x : ℝ) : |smallPart s x| ≤ s := by
    unfold smallPart
    split
    · rename_i h
      exact h.le
    · simpa only [abs_zero] using hs.le
  have hAE : ∀ᵐ x ∂ν, |x| ≤ s := by
    exact (ae_map_iff hM.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2
      (ae_of_all _ hCut)
  have hI : Integrable (fun x : ℝ => x) ν := by
    refine (integrable_const s).mono' (by fun_prop) ?_
    simpa only [Real.norm_eq_abs] using hAE
  have hI₂ : Integrable (fun x : ℝ => x^2) ν := by
    refine (integrable_const (s^2)).mono' (by fun_prop) ?_
    filter_upwards [hAE] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hCenter : (∫ x : ℝ, x ∂ν) = 0 := by
    rw [integral_map hM.aemeasurable (by fun_prop)]
    apply integral_eq_zero_of_map_neg hSym hM
    intro x
    by_cases hx : |x| < s <;> simp [smallPart, abs_neg, hx]
  refine ⟨hAE, hI, hCenter, hI₂, ?_⟩
  have hRaw (u : ℝ) (hu : 0 < u) : μ.real {x | u ≤ |x|} ≤ (C₀/(N : ℝ)) / u^α := by
    refine (hTail u hu).trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left hC.le (mul_pos hNreal (Real.rpow_pos_of_pos hu _)) (by linarith)
  have h := integral_abs_rpow_cutoff_le_of_tail (μ := μ) hα.1 hα.2 hs hRaw
  simp_rw [Real.rpow_two, sq_abs] at h
  have hE (x : ℝ) : (smallPart s x)^2 = {y : ℝ | |y| < s}.indicator (fun y => y^2) x := by
    by_cases hx : |x| < s <;> simp [smallPart, hx]
  change (∫ x : ℝ, x^2 ∂μ.map (smallPart s)) ≤ _
  rw [integral_map hM.aemeasurable (by fun_prop)]
  simp_rw [hE]
  have hS : MeasurableSet {y : ℝ | |y| < s} := measurableSet_belowCutoff s
  rw [integral_indicator hS]
  exact h.trans_eq (by ring)

/-- The scaled entry tail gives the diagonal part of the Schur-error bound. -/
theorem measureReal_diagonal_entry_threshold_le {α C₀ η₀ η t : ℝ}
    (hα : α ∈ Ioo 0 2) (hC : 0 < C₀) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (ht : 1 ≤ t) {N : ℕ} (hN : 0 < N)
    (μ : Measure ℝ)
    (hTail : ∀ u : ℝ, 0 < u → μ.real {x | u ≤ |x|} ≤ C₀ / ((N : ℝ)*u^α + 1)) :
    μ.real {x | t / (Real.sqrt N * η) ≤ |x|} ≤ C₀ * η₀^α * t^(-α/2) := by
  let S := Real.sqrt N
  let u := t/(S*η)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS : 0 < S := Real.sqrt_pos.mpr hNreal
  have hu : 0 < u := div_pos ht₀ (mul_pos hS hη)
  have htα : 0 < t^α := Real.rpow_pos_of_pos ht₀ _
  have hSα : 0 < S^α := Real.rpow_pos_of_pos hS _
  have hηα : 0 < η^α := Real.rpow_pos_of_pos hη _
  have hScale : S^α ≤ (N : ℝ) := by
    calc
      S^α = (N : ℝ)^(α/2) := by
        dsimp only [S]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNreal.le]
        congr 1
        ring
      _ ≤ (N : ℝ)^(1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) (by linarith [hα.2])
      _ = _ := Real.rpow_one _
  calc
    _ ≤ C₀ / ((N : ℝ)*u^α+1) := hTail u hu
    _ ≤ C₀ / ((N : ℝ)*u^α) :=
      div_le_div_of_nonneg_left hC.le (mul_pos hNreal (Real.rpow_pos_of_pos hu _)) (by linarith)
    _ = (C₀ * η^α / t^α) * (S^α / (N : ℝ)) := by
      dsimp only [u]
      rw [Real.div_rpow ht₀.le (mul_nonneg hS.le hη.le), Real.mul_rpow hS.le hη.le]
      field_simp [hSα.ne', hηα.ne', hNreal.ne', htα.ne']
    _ ≤ C₀ * η^α / t^α := mul_le_of_le_one_right (by positivity) ((div_le_one hNreal).mpr hScale)
    _ ≤ C₀ * η₀^α / t^α :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hη.le hη₀ hα.1.le) hC.le) htα.le
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg ht₀.le]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith [hα.1]))
      exact mul_nonneg hC.le (Real.rpow_nonneg (hη.le.trans hη₀) _)


/-- `alphatiestimate`: the retained marginal is symmetric and inherits the
closed entry tail with its original matrix-size denominator. -/
theorem removedEntryMarginal_symm_and_tail {α : ℝ} (hα : 0 < α) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N →
      let ν := (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν)))
      ν.map Neg.neg = ν ∧
        ∀ u : ℝ, 0 < u → ν.real {y | u ≤ |y|} ≤ C / ((N : ℝ)*u^α + 1) := by
  obtain ⟨_, C, _, hC, hTail⟩ := scaledEntryLaw_tail_bounds hα law
  refine ⟨C, hC, ?_⟩
  intro N hN
  let μ := scaledEntryLaw law N
  let R := (N : ℝ)^(-p.ν)
  let f := middlePart R
  have hf : Measurable f := by
    unfold f middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  change (μ.map f).map Neg.neg = μ.map f ∧
    ∀ u : ℝ, 0 < u → (μ.map f).real {y | u ≤ |y|} ≤ C / ((N : ℝ)*u^α + 1)
  constructor
  · rw [Measure.map_map measurable_neg hf]
    have heq : Neg.neg ∘ f = f ∘ Neg.neg := by
      funext x
      by_cases hx : R ≤ |x| <;> simp [f, middlePart, abs_neg, hx]
    rw [heq, ← Measure.map_map hf measurable_neg, scaledEntryLaw_map_neg law N]
  · intro u hu
    rw [map_measureReal_apply hf (measurableSet_le measurable_const (by fun_prop))]
    refine (measureReal_mono ?_).trans ((hTail N hN u hu.le).2)
    intro x hx
    change u ≤ |f x| at hx
    by_cases h : R ≤ |x|
    · simpa [f, middlePart, h] using hx
    · have hn : ¬ u ≤ 0 := not_le.mpr hu
      exact (hn (by simpa [f, middlePart, h] using hx)).elim

end LevyProbe
