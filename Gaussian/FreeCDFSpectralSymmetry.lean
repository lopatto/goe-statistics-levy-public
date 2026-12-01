module

public import Gaussian.FreeSpectralCDF
public import Gaussian.ClassicalQuantileRigidity
public import Gaussian.GOECenter

/-! Translation and reindexing of the physical free cumulative distribution. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Simultaneously translating the energies and poles and permuting the
poles preserves the physical CDF on the closed upper half-plane. -/
theorem freeBranchCDF_reindex_sub (v : ι → ℝ) (e : ι ≃ ι) (a : ℝ)
    {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 ≤ z.im) :
    freeBranchCDF (fun i => v (e i)-a) hs (z-(a : ℂ)) = freeBranchCDF v hs z := by
  let u := fun i => v (e i)-a
  let w := freeBranchPoint v hs z
  let sh := fun q : ℂ => q-(a : ℂ)
  have hden (q : ℂ) (i : ι) : (u i : ℂ)-sh q = (v (e i) : ℂ)-q := by
    unfold u sh
    push_cast
    ring
  have hpole (q : ℂ) (i : ι) : inversePole u (sh q) i = inversePole v q (e i) := by
    rw [inversePole,inversePole,hden]
  have hSt (q : ℂ) : stieltjesVector u (sh q) = stieltjesVector v q := by
    change (Fintype.card ι : ℂ)⁻¹*(∑ i, inversePole u (sh q) i) =
      (Fintype.card ι : ℂ)⁻¹*(∑ i, inversePole v q i)
    simp only [hpole]
    rw [Equiv.sum_comp e (inversePole v q)]
  have hMass (q : ℂ) : characteristicMass u s (sh q) = characteristicMass v s q := by
    unfold characteristicMass
    simp only [hpole]
    rw [Equiv.sum_comp e (fun i => Complex.normSq (inversePole v q i))]
  have hW : w ∈ closedCharacteristicDomain v s := freeBranchPoint_mem v hs z
  have hMem : sh w ∈ closedCharacteristicDomain u s := by
    refine ⟨⟨?_,fun i => ?_⟩,?_⟩
    · change 0 ≤ (sh w).im
      have h : 0 ≤ w.im := hW.1.1
      simpa only [sh,Complex.sub_im,Complex.ofReal_im,sub_zero] using h
    · rw [hden]
      exact hW.1.2 (e i)
    · change characteristicMass u s (sh w) ≤ 1
      rw [hMass]
      exact hW.2
  have hZ : 0 ≤ (sh z).im := by
    simpa only [sh,Complex.sub_im,Complex.ofReal_im,sub_zero] using hz
  have hChar : characteristic u s (sh w) = sh z := by
    unfold characteristic
    rw [hSt]
    have he : w-(s : ℂ)*stieltjesVector v w = z := characteristic_freeBranchPoint v hs hz
    unfold sh
    linear_combination he
  have hW' : freeBranchPoint u hs (sh z) = sh w :=
    characteristic_injOn u hs (freeBranchPoint_mem u hs _) hMem
      ((characteristic_freeBranchPoint u hs hZ).trans hChar.symm)
  change freeBranchCDF u hs (sh z) = _
  unfold freeBranchCDF freeLogPotential
  rw [hW']
  change 1-(freeLogPotentialAtBranch u s (sh w)).im/Real.pi =
    1-(freeLogPotentialAtBranch v s w).im/Real.pi
  unfold freeLogPotentialAtBranch
  rw [hSt]
  have hArg (i : ι) : sh w-(u i : ℂ) = w-(v (e i) : ℂ) := by
    rw [← neg_sub, hden,neg_sub]
  simp only [hArg]
  rw [Equiv.sum_comp e (fun i => Complex.log (w-(v i : ℂ)))]

omit [Fintype ι] [Nonempty ι] in
/-- The increasing spectrum differs from the transform's indexing by
an explicit permutation. -/
theorem exists_ascendingGOEEigenvalue_reindex {n : ℕ} (x : UpperEntries n) :
    ∃ e : Fin n ≃ Fin n, eigenvalue x ∘ e = ascendingGOEEigenvalue x := by
  let e₀ : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let e : Fin n ≃ Fin n := Fin.revPerm.trans ((finCongr (Fintype.card_fin n).symm).trans e₀)
  refine ⟨e,funext fun i => ?_⟩
  unfold ascendingGOEEigenvalue sortedEigenvalue eigenvalue Matrix.IsHermitian.eigenvalues
  simp [e,e₀]

omit [Fintype ι] [Nonempty ι] in
theorem freeBranchCDF_ascendingGOEEigenvalue_eq_eigenvalue {n : ℕ} [Nonempty (Fin n)]
    (x : UpperEntries n) {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 ≤ z.im) :
    freeBranchCDF (ascendingGOEEigenvalue x) hs z = freeBranchCDF (eigenvalue x) hs z := by
  obtain ⟨e,h⟩ := exists_ascendingGOEEigenvalue_reindex x
  rw [← h]
  change freeBranchCDF (fun i => eigenvalue x (e i)) hs z = _
  simpa only [sub_zero,Complex.ofReal_zero,Function.comp_apply] using
    freeBranchCDF_reindex_sub (eigenvalue x) e 0 hs hz

omit [Fintype ι] [Nonempty ι] in
theorem freeBranchCDF_centeredEntries {n : ℕ} [Nonempty (Fin n)]
    (a : ℝ) (x : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    freeBranchCDF (eigenvalue (centeredEntries a x)) hs ((E-a : ℝ) : ℂ) =
      freeBranchCDF (eigenvalue x) hs (E : ℂ) := by
  simp_rw [show eigenvalue (centeredEntries a x) = fun i => eigenvalue x i-a from
    funext fun i => eigenvalue_centeredEntries a x i, Complex.ofReal_sub]
  exact freeBranchCDF_reindex_sub (eigenvalue x) (Equiv.refl _) a hs (by simp)

omit [Fintype ι] [Nonempty ι] in
theorem ascendingGOEEigenvalue_centeredEntries {n : ℕ}
    (a : ℝ) (x : UpperEntries n) (i : Fin n) :
    ascendingGOEEigenvalue (centeredEntries a x) i = ascendingGOEEigenvalue x i-a := by
  let e₀ : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let e : Fin n ≃ Fin n := Fin.revPerm.trans ((finCongr (Fintype.card_fin n).symm).trans e₀)
  have hreindex (y : UpperEntries n) : eigenvalue y (e i) = ascendingGOEEigenvalue y i := by
    unfold ascendingGOEEigenvalue sortedEigenvalue eigenvalue Matrix.IsHermitian.eigenvalues
    simp [e,e₀]
  simpa only [hreindex] using eigenvalue_centeredEntries a x (e i)

omit [Fintype ι] [Nonempty ι] in
theorem empiricalSpectralCDF_centeredEntries {n : ℕ}
    (a : ℝ) (x : UpperEntries n) (E : ℝ) :
    empiricalSpectralCDF (ascendingGOEEigenvalue (centeredEntries a x)) (E-a) =
      empiricalSpectralCDF (ascendingGOEEigenvalue x) E := by
  classical
  unfold empiricalSpectralCDF
  simp_rw [ascendingGOEEigenvalue_centeredEntries,sub_le_sub_iff_right]

end LevyProbe
