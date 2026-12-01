module

public import Local.CavityHeavyTail

/-! Positivity and deterministic covariance bounds for arbitrary deleted-site sets. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

/-- `matrixidentities`: true active index set after deleting the specified sites. -/
abbrev ActiveSites {n : ℕ} (S : Finset (Fin n)) := {i : Fin n // i ∉ S}

theorem card_activeSites {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card (ActiveSites S) = n-S.card := by
  rw [Fintype.card_subtype_compl]
  simp

/-- `siui`, `lambda3`: entrywise imaginary part of the active block of the padded resolvent. -/
def activeMinorImaginaryMatrix {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) : Matrix (ActiveSites S) (ActiveSites S) ℝ :=
  Matrix.of fun i j => (resolventEntry (zeroSites x S) i j E η).im

theorem activeMinorImaginaryMatrix_posSemidef {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (hη : 0 < η) : (activeMinorImaginaryMatrix x S E η).PosSemidef :=
  posSemidef_im_active_resolvent x S E η hη

theorem activeMinorImaginaryMatrix_diag_pos {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (hη : 0 < η) (i : ActiveSites S) :
    0 < activeMinorImaginaryMatrix x S E η i i :=
  diagonalResolvent_im_pos (zeroSites x S) i E η hη

theorem activeMinorImaginaryMatrix_diag_le {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (hη : 0 < η) (i : ActiveSites S) :
    activeMinorImaginaryMatrix x S E η i i ≤ η⁻¹ :=
  (Complex.im_le_norm _).trans (by
    simpa only [one_div, diagonalResolvent] using norm_diagonalResolvent_le_inv (zeroSites x S) i E η hη)

theorem activeMinorImaginaryMatrix_trace_eq {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) : (activeMinorImaginaryMatrix x S E η).trace = (activeTraceSum x S E η).im := by
  have hu : (Finset.univ : Finset (ActiveSites S)) =
      (Finset.univ : Finset (Fin n)).subtype (fun i => i ∉ S) := by
    ext i
    simp
  change (∑ i : ActiveSites S, (diagonalResolvent (zeroSites x S) i E η).im) = _
  rw [hu, Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := fun i : Fin n => i ∉ S) (fun i => (diagonalResolvent (zeroSites x S) i E η).im)]
  rw [activeTraceSum, Complex.im_sum]

theorem activeMinorImaginaryMatrix_trace_le {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (hη : 0 < η) : (activeMinorImaginaryMatrix x S E η).trace ≤ (n : ℝ) / η := by
  have hcard : Fintype.card (ActiveSites S) ≤ n := by rw [card_activeSites]; exact Nat.sub_le ..
  calc
    _ ≤ ∑ _i : ActiveSites S, η⁻¹ :=
      Finset.sum_le_sum fun i _ => activeMinorImaginaryMatrix_diag_le x S E η hη i
    _ = (Fintype.card (ActiveSites S) : ℝ)/η := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) hη.le

/-- `lambda3`: the squared Frobenius bound for every actual active imaginary block. -/
theorem activeMinorImaginaryMatrix_sum_sq_le {n : ℕ} (x : UpperEntries n)
    (S : Finset (Fin n)) (E η : ℝ) (hη : 0 < η) :
    (∑ i : ActiveSites S, ∑ j : ActiveSites S, (activeMinorImaginaryMatrix x S E η i j)^2) ≤
      (n : ℝ) / η^2 := by
  calc
    _ ≤ (activeTraceSum x S E η).im/η := sum_sq_im_active_resolvent_le x S E η hη
    _ ≤ ((n : ℝ)/η)/η := by
      rw [← activeMinorImaginaryMatrix_trace_eq]
      exact div_le_div_of_nonneg_right (activeMinorImaginaryMatrix_trace_le x S E η hη) hη.le
    _ = _ := by ring

private theorem im_real_smul_eq (r : ℝ) (z : ℂ) : (r • z).im = r*z.im := by
  simp [Complex.real_smul, Complex.mul_im]

/-- `sitisi`: diagonal complex quadratic sum over the actual retained sites. -/
def activeDiagonalQuadratic {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (v : ActiveSites S → ℝ) : ℂ :=
  ∑ j, (v j)^2 • diagonalResolvent (zeroSites x S) j E η

/-- `sitisi`: full complex quadratic sum over the actual retained sites. -/
def activeFullQuadratic {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (v : ActiveSites S → ℝ) : ℂ :=
  ∑ j, ∑ k, (v j*v k) • resolventEntry (zeroSites x S) j k E η

/-- `siui`: both the removed and stable row diagonal sums have nonnegative imaginary part. -/
theorem activeDiagonalQuadratic_im_nonneg {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (hη : 0 < η) (v : ActiveSites S → ℝ) :
    0 ≤ (activeDiagonalQuadratic x S E η v).im := by
  rw [activeDiagonalQuadratic, Complex.im_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [im_real_smul_eq]
    exact mul_nonneg (sq_nonneg _) (activeMinorImaginaryMatrix_diag_pos x S E η hη i).le

/-- `siui`: the full Schur quadratic form has nonnegative imaginary part. -/
theorem activeFullQuadratic_im_nonneg {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (hη : 0 < η) (v : ActiveSites S → ℝ) :
    0 ≤ (activeFullQuadratic x S E η v).im := by
  have h := (activeMinorImaginaryMatrix_posSemidef x S E η hη).dotProduct_mulVec_nonneg v
  refine h.trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, activeMinorImaginaryMatrix,
    Matrix.of_apply, activeFullQuadratic, Complex.im_sum, im_real_smul_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


/-- `sitisi`: the ordered off-diagonal part of the active quadratic form. -/
def activeOffDiagonalQuadratic {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (v : ActiveSites S → ℝ) : ℂ :=
  offDiagonalQuadratic (fun j k : ActiveSites S => resolventEntry (zeroSites x S) j k E η) v

theorem activeFullQuadratic_eq_diagonal_add_offDiagonal {n : ℕ} (x : UpperEntries n)
    (S : Finset (Fin n)) (E η : ℝ) (v : ActiveSites S → ℝ) :
    activeFullQuadratic x S E η v =
      activeDiagonalQuadratic x S E η v + activeOffDiagonalQuadratic x S E η v :=
  sum_quadratic_eq_diagonal_add_offDiagonal
    (fun j k : ActiveSites S => resolventEntry (zeroSites x S) j k E η) v

/-- `sitisi`: the surviving row of the pivot after deleting the old sites and the pivot. -/
def activePivotRow {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n)) (i : Fin n) :
    ActiveSites (insert i S) → ℝ :=
  fun j => symmetricFill x i j

/-- `sitisi`: diagonal pivot entry minus the active off-diagonal contribution. -/
def activePivotError {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (i : Fin n) (E η : ℝ) : ℂ :=
  (symmetricFill x i i : ℂ) -
    activeOffDiagonalQuadratic x (insert i S) E η (activePivotRow x S i)

/-- `siui`: the imaginary part of the diagonal sum minus the pivot error is nonnegative. -/
theorem activePivot_denominator_im_nonneg {n : ℕ} (x : UpperEntries n)
    (S : Finset (Fin n)) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    0 ≤ (activeDiagonalQuadratic x (insert i S) E η (activePivotRow x S i) -
      activePivotError x S i E η).im := by
  have h := activeFullQuadratic_im_nonneg x (insert i S) E η hη (activePivotRow x S i)
  rw [activeFullQuadratic_eq_diagonal_add_offDiagonal] at h
  simpa [activePivotError, Complex.sub_im, Complex.add_im, sub_neg_eq_add] using h

private theorem sum_exceptPivot_eq_active {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : Finset (Fin n)) (i : Fin n) (f : Fin n → V) (hf : ∀ j ∈ S, f j = 0) :
    (∑ j : {j : Fin n // j ≠ i}, f j) = ∑ j : ActiveSites (insert i S), f j := by
  let J := {j : Fin n // j ≠ i}
  let K := {j : J // j.val ∉ S}
  have hConditions (j : ActiveSites (insert i S)) : j.val ≠ i ∧ j.val ∉ S := by
    simpa only [Finset.mem_insert, not_or] using j.property
  let e : ActiveSites (insert i S) ≃ K :=
    { toFun := fun j => ⟨⟨j.val, (hConditions j).1⟩, (hConditions j).2⟩
      invFun := fun j => ⟨j.val.val, by
        simp only [Finset.mem_insert, not_or]
        exact ⟨j.val.property, j.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu : (Finset.univ : Finset K) = (Finset.univ : Finset J).subtype fun j => j.val ∉ S := by
    ext j
    simp
  calc
    _ = ∑ j ∈ (Finset.univ : Finset J).filter (fun j => j.val ∉ S), f j.val := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj h => ?_
      apply hf
      by_contra h'
      exact h (Finset.mem_filter.mpr ⟨hj, h'⟩)
    _ = ∑ j : K, f j.val.val := by
      rw [hu, Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j : J => j.val ∉ S)
        (fun j : J => f j.val)]
    _ = _ := (e.sum_comp (fun j : K => f j.val.val)).symm

private theorem activePivotQuad_eq_singleSite {n : ℕ} (x : UpperEntries n)
    (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) (E η : ℝ) (hη : η ≠ 0) :
    (∑ j : {j : Fin n // j ≠ i}, ∑ k : {j : Fin n // j ≠ i},
      complexifiedMatrix (zeroSites x S) i j * minorResolvent (zeroSites x S) i E η j k *
        complexifiedMatrix (zeroSites x S) k i) =
      activeFullQuadratic x (insert i S) E η (activePivotRow x S i) := by
  let Y := zeroSites x S
  let J := {j : Fin n // j ≠ i}
  let K := ActiveSites (insert i S)
  let f (j k : Fin n) := (symmetricFill Y i j * symmetricFill Y i k) •
    resolventEntry (zeroSites x (insert i S)) j k E η
  have hterm (j k : J) :
      complexifiedMatrix Y i j * minorResolvent Y i E η j k * complexifiedMatrix Y k i = f j k := by
    rw [minorResolvent_apply_eq_padded Y i j k E η hη]
    change (symmetricFill Y i j : ℂ) * resolventEntry (zeroSites Y {i}) j k E η *
      (symmetricFill Y k i : ℂ) = _
    rw [show symmetricFill Y k i = symmetricFill Y i k by simp [symmetricFill, min_comm, max_comm]]
    rw [show zeroSites Y {i} = zeroSites x (insert i S) from zeroSites_singleton_after x S i]
    simp only [f, Complex.real_smul, Complex.ofReal_mul]
    ring
  have hzero (j : Fin n) (hj : j ∈ S) : symmetricFill Y i j = 0 := by
    simp [Y, hj]
  have hgood (j : K) : symmetricFill Y i j = symmetricFill x i j := by
    have hj : j.val ∉ S := fun hm => j.property (Finset.mem_insert_of_mem hm)
    simp [Y, hi, hj]
  calc
    _ = ∑ j : J, ∑ k : J, f j k :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hterm j k
    _ = ∑ j : J, ∑ k : K, f j k := by
      apply Finset.sum_congr rfl
      intro j _
      exact sum_exceptPivot_eq_active S i (f j) (fun k hk => by simp [f, hzero k hk])
    _ = ∑ j : K, ∑ k : K, f j k := by
      exact sum_exceptPivot_eq_active S i (fun j => ∑ k : K, f j k)
        (fun j hj => by simp [f, hzero j hj])
    _ = _ := by
      unfold activeFullQuadratic
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [f, hgood, activePivotRow]

/-- `gii1`, `lambdaestimate`: the pivot Schur identity holds at every deletion depth. -/
theorem activePivotResolvent_eq_cavity_reciprocal {n : ℕ} (x : UpperEntries n)
    (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) (E η : ℝ) (hη : η ≠ 0) :
    diagonalResolvent (zeroSites x S) i E η =
      (activePivotError x S i E η - ((E : ℂ) + (η : ℂ)*Complex.I) -
        activeDiagonalQuadratic x (insert i S) E η (activePivotRow x S i))⁻¹ := by
  have h := inv_diagonalResolvent_eq_sum_minor (zeroSites x S) i E η hη
  rw [activePivotQuad_eq_singleSite x S hi E η hη, activeFullQuadratic_eq_diagonal_add_offDiagonal] at h
  have hs : complexifiedMatrix (zeroSites x S) i i = (symmetricFill x i i : ℂ) := by
    change (symmetricFill (zeroSites x S) i i : ℂ) = _
    simp [hi]
  rw [hs] at h
  have he : (diagonalResolvent (zeroSites x S) i E η)⁻¹ =
      activePivotError x S i E η - ((E : ℂ) + (η : ℂ)*Complex.I) -
        activeDiagonalQuadratic x (insert i S) E η (activePivotRow x S i) := by
    rw [h]
    unfold activePivotError
    ring
  rw [← he, inv_inv]

end LevyProbe
