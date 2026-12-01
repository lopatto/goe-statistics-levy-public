module

public import Gaussian.GOEMinor
public import Reduction.SpectrumMeasurability
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-! Interlacing and spectral counts for a principal block of codimension one. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace LevyProbe

/-- `correlation`: the decreasing enumeration, with multiplicities, used for interlacing. -/
def sortedEigenvalue {n : ℕ} (x : UpperEntries n) (i : Fin n) : ℝ :=
  (symmetricFill_isHermitian x).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

theorem sortedEigenvalue_antitone {n : ℕ} (x : UpperEntries n) : Antitone (sortedEigenvalue x) :=
  fun _ _ hij => (symmetricFill_isHermitian x).eigenvalues₀_antitone hij

/-- Reindex the eigenvalue enumeration by the decreasing spectral labels. -/
def eigenvalueReindex (n : ℕ) : Fin n ≃ Fin n :=
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  e.symm.trans (finCongr (Fintype.card_fin n))

/-- The two spectral enumerations agree under the specified reindexing. -/
theorem sortedEigenvalue_reindex {n : ℕ} (x : UpperEntries n) (i : Fin n) :
    sortedEigenvalue x (eigenvalueReindex n i) = eigenvalue x i := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  change (symmetricFill_isHermitian x).eigenvalues₀
    (Fin.cast (Fintype.card_fin n).symm ((eigenvalueReindex n) i)) =
      (symmetricFill_isHermitian x).eigenvalues₀ (e.symm i)
  congr 1

/-- `correlation`: each sorted eigenvalue is Borel measurable. -/
theorem measurable_sortedEigenvalue {n : ℕ} (i : Fin n) :
    Measurable (fun x : UpperEntries n => sortedEigenvalue x i) := by
  have h (x : UpperEntries n) := sortedEigenvalue_reindex x ((eigenvalueReindex n).symm i)
  have heq : (fun x : UpperEntries n => sortedEigenvalue x i) =
      fun x => eigenvalue x ((eigenvalueReindex n).symm i) := by
    funext x
    simpa only [Equiv.apply_symm_apply] using h x
  rw [heq]
  exact measurable_eigenvalue _

/-- `universalityperturbation3`: positive scalar multiplication scales the decreasing spectrum. -/
theorem sortedEigenvalue_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : UpperEntries n) (i : Fin n) :
    sortedEigenvalue (c • x) i = c * sortedEigenvalue x i := by
  let j := Fin.cast (Fintype.card_fin n).symm i
  let T := Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n) (symmetricFill x)
  let S := Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n) (symmetricFill (c • x))
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmetricFill_isHermitian x)
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmetricFill_isHermitian (c • x))
  have hsmul : S = c • T := by
    dsimp only [S, T]
    rw [show symmetricFill (c • x) = c • symmetricFill x from rfl, map_smul]
  have hform (v : EuclideanSpace ℝ (Fin n)) :
      RCLike.re ⟪S v, v⟫_ℝ = c * RCLike.re ⟪T v, v⟫_ℝ := by
    rw [hsmul]
    simp [inner_smul_left]
  change hS.eigenvalues finrank_euclideanSpace j = c * hT.eigenvalues finrank_euclideanSpace j
  apply le_antisymm
  · obtain ⟨V, hdim, hV⟩ := hS.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace j
    obtain ⟨v, hv, hnorm, hupper⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue
      finrank_euclideanSpace j V hdim
    exact (hV v hv hnorm).trans ((hform v).le.trans (mul_le_mul_of_nonneg_left hupper hc))
  · obtain ⟨V, hdim, hV⟩ := hT.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace j
    obtain ⟨v, hv, hnorm, hupper⟩ := hS.exists_unit_vector_re_inner_le_eigenvalue
      finrank_euclideanSpace j V hdim
    exact (mul_le_mul_of_nonneg_left (hV v hv hnorm) hc).trans ((hform v).ge.trans hupper)

private theorem eigenvalues₀_eq_of_matrix_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst B
  rfl

/-- `universalityperturbation3`: Cauchy interlacing in the sorted Fin convention. -/
theorem sortedEigenvalue_principal_interlaces {n : ℕ} (f : Fin n ↪o Fin (n + 1))
    (x : UpperEntries (n + 1)) (i : Fin n) :
    sortedEigenvalue x i.succ ≤ sortedEigenvalue (principalUpperEntries f x) i ∧
      sortedEigenvalue (principalUpperEntries f x) i ≤ sortedEigenvalue x i.castSucc := by
  let hA := symmetricFill_isHermitian x
  let j := Fin.cast (Fintype.card_fin n).symm i
  have hB := eigenvalues₀_eq_of_matrix_eq (symmetricFill_isHermitian (principalUpperEntries f x))
    (hA.submatrix f.toEmbedding) (symmetricFill_principalUpperEntries f x)
  change hA.eigenvalues₀ _ ≤ (symmetricFill_isHermitian (principalUpperEntries f x)).eigenvalues₀ j ∧
    (symmetricFill_isHermitian (principalUpperEntries f x)).eigenvalues₀ j ≤ hA.eigenvalues₀ _
  rw [hB]
  constructor
  · have hfin : Fin.cast (Fintype.card_fin (n+1)).symm i.succ =
      Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f.toEmbedding))
        (j.addNat (Fintype.card (Fin (n + 1)) - Fintype.card (Fin n))) := by
      apply Fin.ext
      simp [j]
    rw [hfin]
    exact hA.eigenvalues₀_le_eigenvalues₀_submatrix f.toEmbedding j
  · exact hA.eigenvalues₀_submatrix_le f.toEmbedding j

/-- `universalityperturbation3`: the spectral count in a closed interval. -/
def spectralCount {n : ℕ} (x : UpperEntries n) (a b : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => sortedEigenvalue x i ∈ Icc a b)).card

/-- `correlation`: counting with the factorial-sum indexing gives the same interval count. -/
theorem spectralCount_eq_card_eigenvalue {n : ℕ} (x : UpperEntries n) (a b : ℝ) :
    spectralCount x a b = (Finset.univ.filter (fun i : Fin n => eigenvalue x i ∈ Icc a b)).card := by
  classical
  unfold spectralCount
  symm
  apply Finset.card_bij (fun i _ => eigenvalueReindex n i)
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, sortedEigenvalue_reindex] using hi
  · intro i _ j _ h
    exact (eigenvalueReindex n).injective h
  · intro j hj
    let i := (eigenvalueReindex n).symm j
    refine ⟨i, ?_, (eigenvalueReindex n).apply_symm_apply j⟩
    rw [Finset.mem_filter, ← sortedEigenvalue_reindex, show (eigenvalueReindex n) i = j from
      (eigenvalueReindex n).apply_symm_apply j]
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

/-- `universalityperturbation3`: a finite interval count is Borel measurable. -/
theorem measurable_spectralCount {n : ℕ} (a b : ℝ) :
    Measurable (fun x : UpperEntries n => spectralCount x a b) := by
  classical
  have hs (x : UpperEntries n) : spectralCount x a b =
      ∑ i : Fin n, if sortedEigenvalue x i ∈ Icc a b then 1 else 0 := by
    simp [spectralCount]
  simp_rw [hs]
  apply Finset.measurable_sum _
  intro i _
  exact Measurable.ite ((measurable_sortedEigenvalue i) measurableSet_Icc) measurable_const measurable_const

/-- `universalityperturbation3`: in a fixed interval the smaller matrix has at most one
more eigenvalue than the larger matrix. -/
theorem spectralCount_principal_le_add_one {n : ℕ} (f : Fin n ↪o Fin (n+1))
    (x : UpperEntries (n+1)) (a b : ℝ) :
    spectralCount (principalUpperEntries f x) a b ≤ spectralCount x a b + 1 := by
  classical
  let y := principalUpperEntries f x
  let s := Finset.univ.filter (fun i : Fin n => sortedEigenvalue y i ∈ Icc a b)
  let t := Finset.univ.filter (fun i : Fin (n+1) => sortedEigenvalue x i ∈ Icc a b)
  change s.card ≤ t.card + 1
  by_cases hs : s.Nonempty
  · let imax := s.max' hs
    have hmax : imax ∈ s := s.max'_mem hs
    have ha : a ≤ sortedEigenvalue y imax := ((Finset.mem_filter.mp hmax).2).1
    have hsubset : (s.erase imax).map (Fin.succEmb n) ⊆ t := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      have hi' := Finset.mem_erase.mp hi
      have himax : i < imax := lt_of_le_of_ne (s.le_max' i hi'.2) hi'.1
      have hil : i.val < imax.val := himax
      let k : Fin n := ⟨i.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hil) imax.isLt⟩
      have hkmax : k ≤ imax := by change i.val + 1 ≤ imax.val; omega
      have hcast : k.castSucc = i.succ := Fin.ext rfl
      have hlow : a ≤ sortedEigenvalue x i.succ :=
        (ha.trans ((sortedEigenvalue_antitone y) hkmax)).trans
          (hcast ▸ (sortedEigenvalue_principal_interlaces f x k).2)
      have hhigh : sortedEigenvalue x i.succ ≤ b :=
        (sortedEigenvalue_principal_interlaces f x i).1.trans ((Finset.mem_filter.mp hi'.2).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hlow, hhigh⟩⟩
    have hcard := Finset.card_le_card hsubset
    rw [Finset.card_map, Finset.card_erase_of_mem hmax] at hcard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty]
    omega

/-- `universalityperturbation3`: an interval count is monotone under enlarging the interval. -/
theorem spectralCount_mono {n : ℕ} (x : UpperEntries n) {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) :
    spectralCount x a b ≤ spectralCount x c d := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_, ha', hb'⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans ha', hb'.trans hb⟩

/-- `universalityperturbation3`: a spectral count for a positively scaled matrix
is the count in the correspondingly rescaled interval. -/
theorem spectralCount_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (x : UpperEntries n) (a b : ℝ) :
    spectralCount (c • x) a b = spectralCount x (a / c) (b / c) := by
  classical
  unfold spectralCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc, sortedEigenvalue_smul hc.le]
  rw [div_le_iff₀ hc, le_div_iff₀ hc, mul_comm c]

end LevyProbe
