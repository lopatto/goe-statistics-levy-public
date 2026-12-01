module

public import Local.Resolvent
public import EntryLaw.CoupledPairs

/-! Exchangeability of the reflected iid upper triangle and its resolvent. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

private theorem rowUpperIndex_comm {n : ℕ} (i j : Fin n) : rowUpperIndex i j = rowUpperIndex j i := by
  simp [rowUpperIndex, min_comm, max_comm]

private theorem rowUpperIndex_order {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) :
    rowUpperIndex (f (min i j)) (f (max i j)) = rowUpperIndex (f i) (f j) := by
  rcases le_total i j with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, rowUpperIndex_comm]

private theorem rowUpperIndex_of_upper {n : ℕ} (a : UpperIndex n) :
    rowUpperIndex a.1.1 a.1.2 = a := by
  apply Subtype.ext
  simp [rowUpperIndex, min_eq_left a.property, max_eq_right a.property]

/-- The induced permutation of the independent upper-triangular coordinate labels. -/
def permuteUpperIndex {n : ℕ} (e : Fin n ≃ Fin n) : UpperIndex n ≃ UpperIndex n where
  toFun a := rowUpperIndex (e a.1.1) (e a.1.2)
  invFun a := rowUpperIndex (e.symm a.1.1) (e.symm a.1.2)
  left_inv a := by
    change rowUpperIndex (e.symm (min (e a.1.1) (e a.1.2)))
      (e.symm (max (e a.1.1) (e a.1.2))) = a
    rw [rowUpperIndex_order]
    simp [rowUpperIndex_of_upper]
  right_inv a := by
    change rowUpperIndex (e (min (e.symm a.1.1) (e.symm a.1.2)))
      (e (max (e.symm a.1.1) (e.symm a.1.2))) = a
    rw [rowUpperIndex_order]
    simp [rowUpperIndex_of_upper]

/-- `sdiff`: permute both matrix indices of the reflected upper triangle. -/
def permuteUpper {n : ℕ} (e : Fin n ≃ Fin n) (x : UpperEntries n) : UpperEntries n :=
  fun a => symmetricFill x (e a.1.1) (e a.1.2)

theorem symmetricFill_permuteUpper {n : ℕ} (e : Fin n ≃ Fin n) (x : UpperEntries n)
    (i j : Fin n) : symmetricFill (permuteUpper e x) i j = symmetricFill x (e i) (e j) := by
  change x (rowUpperIndex (e (min i j)) (e (max i j))) = x (rowUpperIndex (e i) (e j))
  rw [rowUpperIndex_order]

/-- `sdiff`: spectral resolvent entries transform by the same simultaneous permutation. -/
theorem resolventEntry_permuteUpper {n : ℕ} (e : Fin n ≃ Fin n) (x : UpperEntries n)
    (i j : Fin n) (E η : ℝ) (hη : η ≠ 0) :
    resolventEntry (permuteUpper e x) i j E η = resolventEntry x (e i) (e j) E η := by
  have hShift : shiftedMatrix (permuteUpper e x) E η = (shiftedMatrix x E η).submatrix e e := by
    ext i j
    have hEntry := symmetricFill_permuteUpper e x i j
    simp [shiftedMatrix, Matrix.diagonal_apply, e.apply_eq_iff_eq, hEntry]
  have hx := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M (e i) (e j))
    (matrixOf_resolventEntry_eq_inv x E η hη)
  have hy := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
    (matrixOf_resolventEntry_eq_inv (permuteUpper e x) E η hη)
  rw [hShift, Matrix.inv_submatrix_equiv] at hy
  exact hy.trans hx.symm

/-- `sdiff`: the iid upper measure is invariant under simultaneous row and column permutations. -/
theorem measurePreserving_permuteUpper {n : ℕ} (e : Fin n ≃ Fin n)
    (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (permuteUpper e) (Measure.pi fun _ : UpperIndex n => μ)
      (Measure.pi fun _ : UpperIndex n => μ) := by
  let eU := permuteUpperIndex e
  have h := (measurePreserving_piCongrLeft (fun _ : UpperIndex n => μ) eU).symm
    (MeasurableEquiv.piCongrLeft (fun _ : UpperIndex n => ℝ) eU)
  exact h

/-- `sdiff`: every diagonal resolvent has the same expected absolute value. -/
theorem integral_norm_diagonalResolvent_eq {n : ℕ} (i j : Fin n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (E η : ℝ) (hη : 0 < η) :
    (∫ x, ‖diagonalResolvent x i E η‖ ∂(Measure.pi fun _ : UpperIndex n => μ)) =
      ∫ x, ‖diagonalResolvent x j E η‖ ∂(Measure.pi fun _ : UpperIndex n => μ) := by
  let e := Equiv.swap i j
  let P := Measure.pi fun _ : UpperIndex n => μ
  let f (x : UpperEntries n) := ‖diagonalResolvent x i E η‖
  have hMap := measurePreserving_permuteUpper e μ
  have hf : Measurable f := (continuous_resolventEntry i i E η hη.ne').norm.measurable
  have hComp : (∫ x, f (permuteUpper e x) ∂P) = ∫ x, f x ∂P := by
    rw [← integral_map hMap.measurable.aemeasurable hf.aestronglyMeasurable, hMap.map_eq]
  calc
    _ = ∫ x, f (permuteUpper e x) ∂P := hComp.symm
    _ = _ := by
      have he : e i = j := Equiv.swap_apply_left i j
      simp [f, P, diagonalResolvent, resolventEntry_permuteUpper e _ _ _ E η hη.ne', he]

end LevyProbe
