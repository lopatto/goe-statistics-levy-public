module

public import Gaussian.GOEInterlacing
public import Gaussian.GOESpectral
public import Rigidity.Flow.JointDensity

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Rigidity Polynomial
open scoped BigOperators

namespace LevyProbe

private theorem real_betaF : betaF ℝ = 1 := by simp [betaF]

private theorem gbeEntryLaw_real_eq_goe_entry (n : ℕ) (p : UpperIndex n) :
    gbeEntryLaw ℝ n p = gaussianReal 0
      (⟨(if p.1.1 = p.1.2 then 2 else 1) / (n : ℝ), by positivity⟩ : NNReal) := by
  unfold gbeEntryLaw
  rw [real_betaF, one_mul]
  by_cases h : p.1.1 = p.1.2
  · simp only [h, ite_true, RCLike.ofReal_real_eq_id]
    rw [Measure.map_id]
    exact congrArg (gaussianReal 0) (NNReal.eq (Real.coe_toNNReal _ (by positivity)))
  · have hI : (RCLike.I : ℝ) = 0 := rfl
    simp only [h, ite_false, RCLike.ofReal_real_eq_id, id_eq, hI, mul_zero, add_zero]
    change ((gaussianReal 0 (1 / (n : ℝ)).toNNReal).prod
      (gaussianReal 0 (1 / (n : ℝ)).toNNReal)).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact congrArg (gaussianReal 0) (NNReal.eq (Real.coe_toNNReal _ (by positivity)))

/-- The Gaussian-β entry product at β = 1 is exactly the manuscript's GOE. -/
theorem gbeEnsemble_prodLaw_real_eq_goe (n : ℕ) : (gbeEnsemble ℝ n).prodLaw = goe n := by
  unfold Ensemble.prodLaw goe
  congr 1
  funext p
  exact gbeEntryLaw_real_eq_goe_entry n p

/-- The real Rigidity carrier fills the same symmetric upper entries as the manuscript. -/
theorem toMatrix_ofPair_real_eq_symmetricFill {n : ℕ} (x : UpperEntries n) :
    (Herm.ofPair x).toMatrix = symmetricFill x := by
  rw [Herm.toMatrix_ofPair]
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [Rigidity.toMatrix, Rigidity.Pair.mk', symmetricFill, h.le]
  · simp [Rigidity.toMatrix, Rigidity.Pair.mk', symmetricFill]
  · simp [Rigidity.toMatrix, Rigidity.Pair.mk', symmetricFill, h.le, not_le_of_gt h]

private theorem eigAsc_eq_of_matrix_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) : eigAsc hA = eigAsc hB := by
  subst B
  rfl

/-- Ascending ordering of the manuscript matrix spectrum. -/
def ascendingGOEEigenvalue {n : ℕ} (x : UpperEntries n) (i : Fin n) : ℝ :=
  sortedEigenvalue x i.rev

theorem eigVec_ofPair_real_eq_ascendingGOEEigenvalue {n : ℕ} (x : UpperEntries n) :
    eigVec (Herm.ofPair x) = ascendingGOEEigenvalue x := by
  unfold eigVec
  change eigAsc (Herm.isHermitian (Herm.ofPair x)) = _
  rw [eigAsc_eq_of_matrix_eq (toMatrix_ofPair_real_eq_symmetricFill x)
    (Herm.isHermitian _) (symmetricFill_isHermitian x)]
  rfl

/-- The normalized manuscript GOE's ascending eigenvalues have the exact β = 1
Vandermonde joint distribution on the increasing chamber. -/
theorem map_ascendingGOEEigenvalue_goe (n : ℕ) :
    (goe n).map ascendingGOEEigenvalue = muStar 1 n := by
  rw [← gbeEnsemble_prodLaw_real_eq_goe]
  have hmap : ((gbeEnsemble ℝ n).hermLaw).map eigVec =
      ((gbeEnsemble ℝ n).prodLaw).map (eigVec ∘ Herm.ofPair) := by
    unfold Ensemble.hermLaw
    exact Measure.map_map (continuous_eigVec n).measurable (Herm.measurable_ofPair n)
  have hfun (x : UpperEntries n) : (eigVec ∘ Herm.ofPair) x = ascendingGOEEigenvalue x :=
    eigVec_ofPair_real_eq_ascendingGOEEigenvalue x
  rw [← funext hfun, ← hmap, gbeEnsemble_hermLaw, ← gbeLaw, gbeLaw_eq_muStar, real_betaF]

private theorem continuous_realHermOfPair (n : ℕ) :
    Continuous (Herm.ofPair : UpperEntries n → Herm ℝ n) := by
  have hc (i j : Fin n) : Continuous (fun x : UpperEntries n => Rigidity.toMatrix x i j) := by
    simp only [Rigidity.toMatrix, Matrix.of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_star.comp (continuous_apply _)
    · exact RCLike.continuous_ofReal.comp (RCLike.continuous_re.comp (continuous_apply _))
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_)) _
  by_cases h : q.2.2 = 0
  · simp only [h, ↓reduceIte]
    exact RCLike.continuous_re.comp (hc _ _)
  · simp only [h, ↓reduceIte]
    exact RCLike.continuous_im.comp (hc _ _)

/-- The ascending real spectrum is continuous in the upper entries. -/
theorem continuous_ascendingGOEEigenvalues (n : ℕ) :
    Continuous (ascendingGOEEigenvalue : UpperEntries n → Fin n → ℝ) := by
  rw [show (ascendingGOEEigenvalue : UpperEntries n → Fin n → ℝ) = eigVec ∘ Herm.ofPair from
    funext fun x => (eigVec_ofPair_real_eq_ascendingGOEEigenvalue x).symm]
  exact (continuous_eigVec n).comp (continuous_realHermOfPair n)

/-- The real diagonal of the Rigidity carrier is the filled diagonal in manuscript coordinates. -/
theorem herm_diag_real_eq_ofPair {n : ℕ} (d : Fin n → ℝ) :
    Herm.diag (𝕜 := ℝ) d = Herm.ofPair (diagonalEntries d) := by
  simp only [Herm.diag, RCLike.ofReal_real_eq_id, id_eq]
  rfl

/-- The ascending spectrum of a real diagonal with ordered entries is exactly that diagonal. -/
theorem ascendingGOEEigenvalue_diagonalEntries {n : ℕ} {d : Fin n → ℝ} (hd : Monotone d) :
    ascendingGOEEigenvalue (diagonalEntries d) = d := by
  rw [← eigVec_ofPair_real_eq_ascendingGOEEigenvalue, ← herm_diag_real_eq_ofPair, eigVec_diag hd]

private def ascendingEigenvalueReindex (n : ℕ) : Fin n ≃ Fin n :=
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  Fin.revPerm.trans ((finCongr (Fintype.card_fin n).symm).trans e)

private theorem eigenvalue_reindex_ascending {n : ℕ} (x : UpperEntries n) (i : Fin n) :
    eigenvalue x (ascendingEigenvalueReindex n i) = ascendingGOEEigenvalue x i := by
  unfold ascendingGOEEigenvalue sortedEigenvalue eigenvalue Matrix.IsHermitian.eigenvalues ascendingEigenvalueReindex
  simp

/-- `correlation`: the ascending eigenvalue tuple differs from the manuscript
enumeration by a permutation, including at repeated eigenvalues. -/
theorem exists_perm_ascendingGOEEigenvalue {n : ℕ} (x : UpperEntries n) :
    ∃ σ : Equiv.Perm (Fin n), ascendingGOEEigenvalue x = eigenvalue x ∘ σ :=
  ⟨ascendingEigenvalueReindex n, funext fun i => (eigenvalue_reindex_ascending x i).symm⟩

/-- Orthogonal conjugation preserves the ascending real spectrum. -/
theorem ascendingGOEEigenvalue_orthogonalConjugation {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : UpperEntries n) : ascendingGOEEigenvalue (orthogonalConjugation U x) = ascendingGOEEigenvalue x := by
  funext i
  rw [← eigenvalue_reindex_ascending, ← eigenvalue_reindex_ascending, eigenvalue_orthogonalConjugation]

/-- The characteristic polynomial factors over the manuscript's ascending eigenvalues. -/
theorem charpoly_symmetricFill_ascending {n : ℕ} (x : UpperEntries n) :
    (symmetricFill x).charpoly = ∏ i, (X - C (ascendingGOEEigenvalue x i)) := by
  rw [(symmetricFill_isHermitian x).charpoly_eq]
  change (∏ i : Fin n, (X - C (eigenvalue x i))) = _
  rw [← Equiv.prod_comp (ascendingEigenvalueReindex n) (fun i => X - C (eigenvalue x i))]
  simp_rw [eigenvalue_reindex_ascending]

end LevyProbe
