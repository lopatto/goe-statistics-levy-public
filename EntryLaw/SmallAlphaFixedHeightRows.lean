module

public import EntryLaw.QuadraticTruncation
public import EntryLaw.CoupledPairs

/-! Tight row square sums from the actual removal entry tail. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- At a single site the squared row norm is bounded with uniform positive
probability, despite the untruncated heavy tail. -/
theorem exists_removedLaw_rowSquares_bound {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n : ℕ} (i : Fin n),
      1/2 ≤ (removedLawAtCutoff p law n).real {x | (∑ j : Fin n, (x (rowUpperIndex i j))^2) ≤ R} := by
  obtain ⟨C,hC,h⟩ := removedEntryMarginal_symm_and_tail hα.1 p law
  let T := max 1 ((4*C)^((1:ℝ)/α))
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hTC : 4*C ≤ T^α := by
    have hT' : ((4*C)^((1:ℝ)/α))^α ≤ T^α := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hα.1.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ 4*C),one_div,inv_mul_cancel₀ hα.1.ne',Real.rpow_one] at hT'
    exact hT'
  let B := (C/(1-α/2))*T^(2-α)
  have hB : 0 ≤ B := mul_nonneg (div_nonneg hC.le (by linarith [hα.2])) (Real.rpow_nonneg hT.le _)
  let R := 4*B+1
  have hR₁ : 1 ≤ R := by dsimp only [R]; linarith
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  refine ⟨R,hR₁,?_⟩
  intro n i
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hSym,hTail⟩ := h n hn
  let μ := (scaledEntryLaw law n).map (middlePart ((n : ℝ)^(-p.ν)))
  let P := Measure.pi (fun _ : UpperIndex n => μ)
  have hμ : Measurable (middlePart ((n : ℝ)^(-p.ν))) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hμ.aemeasurable).2 inferInstance
  have hP : removedLawAtCutoff p law n = P := removedLawAtCutoff_eq_pi_map p law n
  rw [hP]
  let U (x : UpperEntries n) := ∑ j : Fin n, (x (rowUpperIndex i j))^2
  let V (j : Fin n) (x : UpperEntries n) := (smallPart T (x (rowUpperIndex i j)))^2
  let S (x : UpperEntries n) := ∑ j : Fin n, V j x
  let A (j : Fin n) : Set (UpperEntries n) := {x | T ≤ |x (rowUpperIndex i j)|}
  let D : Set (UpperEntries n) := {x | R ≤ S x}
  let G : Set (UpperEntries n) := {x | U x ≤ R}
  have hM : Measurable U := Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply (rowUpperIndex i j)).pow_const 2
  have hVM (j : Fin n) : Measurable (V j) := ((measurable_smallPart_entryLaw T).comp
    (measurable_pi_apply (rowUpperIndex i j))).pow_const _
  have hSM : Measurable S := Finset.measurable_fun_sum _ fun j _ => hVM j
  have hGM : MeasurableSet G := measurableSet_le hM measurable_const
  have hDM : MeasurableSet D := measurableSet_le measurable_const hSM
  have hAR (j : Fin n) : P.real (A j) ≤ C/((n : ℝ)*T^α+1) := by
    have hEval := measurePreserving_eval (fun _ : UpperIndex n => μ) (rowUpperIndex i j)
    have hSet : MeasurableSet {y : ℝ | T ≤ |y|} := measurableSet_le measurable_const continuous_abs.measurable
    have hShift : P.real (A j) = μ.real {y | T ≤ |y|} := by
      rw [← hEval.map_eq,map_measureReal_apply hEval.measurable hSet]
      rfl
    exact hShift.trans_le (hTail T hT)
  have hTail : P.real (⋃ j, A j) ≤ 1/4 := by
    have hSum : P.real (⋃ j, A j) ≤ (n : ℝ)*(C/((n : ℝ)*T^α+1)) := by
      calc
        _ ≤ ∑ j, P.real (A j) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _j : Fin n, C/((n : ℝ)*T^α+1) := Finset.sum_le_sum fun j _ => hAR j
        _ = _ := by simp [nsmul_eq_mul]
    have hTα : 0 < T^α := Real.rpow_pos_of_pos hT _
    calc
      _ ≤ (n : ℝ)*(C/((n : ℝ)*T^α+1)) := hSum
      _ ≤ (n : ℝ)*(C/((n : ℝ)*T^α)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hC.le (mul_pos hN hTα) (by linarith)) hN.le
      _ = C/T^α := by field_simp [hN.ne',hTα.ne']
      _ ≤ 1/4 := (div_le_iff₀ hTα).2 (by linarith)
  have hTrunc := smallPart_map_centered_moments hα hC hT hn μ hSym (fun u hu => (h n hn).2 u hu)
  have hVII (j : Fin n) : Integrable (V j) P := by
    have hI : Integrable (fun y : ℝ => y^2) (μ.map (smallPart T)) := hTrunc.2.2.2.1
    have hP1 := (integrable_map_measure (μ := μ) (f := smallPart T) (g := fun y : ℝ => y^2)
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ => y^2) (μ.map (smallPart T)))
      (measurable_smallPart_entryLaw T).aemeasurable).1 hI
    exact (measurePreserving_eval (fun _ : UpperIndex n => μ) (rowUpperIndex i j)).integrable_comp_of_integrable hP1
  have hVI (j : Fin n) : (∫ x, V j x ∂P) ≤ B/(n : ℝ) := by
    have hEval := measurePreserving_eval (fun _ : UpperIndex n => μ) (rowUpperIndex i j)
    have hPow : Measurable (fun y : ℝ => (smallPart T y)^2) := (measurable_smallPart_entryLaw T).pow_const _
    have hMap : (∫ x, V j x ∂P) = ∫ y, (smallPart T y)^2 ∂μ := by
      have h := integral_map (μ := P) hEval.measurable.aemeasurable hPow.aestronglyMeasurable
      rw [hEval.map_eq] at h
      exact h.symm
    rw [hMap,← integral_map (measurable_smallPart_entryLaw T).aemeasurable (by fun_prop :
      AEStronglyMeasurable (fun y : ℝ => y^2) (μ.map (smallPart T)))]
    exact hTrunc.2.2.2.2.trans_eq (by dsimp only [B]; ring)
  have hSI : Integrable S P := integrable_finsetSum _ fun j _ => hVII j
  have hEx : (∫ x, S x ∂P) ≤ B := by
    unfold S
    rw [integral_finsetSum _ fun j _ => hVII j]
    calc
      _ ≤ ∑ _j : Fin n, B/(n : ℝ) := Finset.sum_le_sum fun j _ => hVI j
      _ = B := by simp [nsmul_eq_mul]; field_simp [hN.ne']
  have hMark : P.real D ≤ 1/4 := by
    have hInd : Integrable (D.indicator (fun _ : UpperEntries n => R)) P := (integrable_const _).indicator hDM
    have hLe (x : UpperEntries n) : D.indicator (fun _ : UpperEntries n => R) x ≤ S x := by
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx]
        exact hx
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg fun j _ => sq_nonneg _
    have h := (integral_mono hInd hSI hLe).trans hEx
    rw [integral_indicator_const _ hDM,smul_eq_mul] at h
    have hBound := (le_div_iff₀ hR).2 h
    exact hBound.trans ((div_le_iff₀ hR).2 (by dsimp only [R]; linarith))
  have hSub : Gᶜ ⊆ (⋃ j, A j) ∪ D := by
    intro x hx
    by_cases hA : x ∈ ⋃ j, A j
    · exact Or.inl hA
    · right
      have hEq : S x = U x := by
        apply Finset.sum_congr rfl
        intro j _
        have hj : ¬ T ≤ |x (rowUpperIndex i j)| := fun h => hA (mem_iUnion.mpr ⟨j,h⟩)
        simp only [V,smallPart,ite_eq_left (lt_of_not_ge hj)]
      change R ≤ S x
      exact (lt_of_not_ge hx).le.trans_eq hEq.symm
  have hBad : P.real Gᶜ ≤ 1/2 :=
    (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (by linarith))
  rw [measureReal_compl hGM,probReal_univ] at hBad
  exact (show 1/2 ≤ P.real G by linarith)

end LevyProbe
