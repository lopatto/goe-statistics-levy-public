module

public import Reduction.Contracts
import TauCeti.Analysis.Matrix.Resolvent.LeaveOneOut
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Finite resolvent identities in the real symmetric matrix coordinates. -/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace LevyProbe

/-- `matrixidentities`: complexification of the real symmetric matrix. -/
def complexifiedMatrix {n : ℕ} (x : UpperEntries n) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix (symmetricFill x)

theorem complexifiedMatrix_isHermitian {n : ℕ} (x : UpperEntries n) :
    (complexifiedMatrix x).IsHermitian :=
  (symmetricFill_isHermitian x).map Complex.ofReal (fun a => by simp)

private theorem shiftedMatrix_eq_sub_scalar {n : ℕ} (x : UpperEntries n) (E η : ℝ) :
    shiftedMatrix x E η = complexifiedMatrix x - ((E : ℂ) + (η : ℂ) * Complex.I) • 1 := by
  rw [Matrix.smul_one_eq_diagonal]
  rfl

private theorem shiftedMatrix_submatrix_eq_sub_scalar {n : ℕ} {ι : Type*} [DecidableEq ι]
    (x : UpperEntries n) (e : ι → Fin n) (he : Function.Injective e) (E η : ℝ) :
    (shiftedMatrix x E η).submatrix e e =
      (complexifiedMatrix x).submatrix e e - ((E : ℂ) + (η : ℂ) * Complex.I) • 1 := by
  rw [shiftedMatrix_eq_sub_scalar]
  ext i j
  simp [Matrix.one_apply, he.eq_iff]

/-- `matrixidentities`: each spectral entry is the corresponding ordinary matrix inverse entry. -/
theorem resolventEntry_eq_inv_sub_scalar {n : ℕ} (x : UpperEntries n) (i j : Fin n)
    (E η : ℝ) (hη : η ≠ 0) :
    resolventEntry x i j E η =
      (complexifiedMatrix x - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ i j := by
  have h := congrArg (fun R : Matrix (Fin n) (Fin n) ℂ => R i j)
    (matrixOf_resolventEntry_eq_inv x E η hη)
  simpa only [Matrix.of_apply, shiftedMatrix_eq_sub_scalar] using h

/-- `matrixidentities`: the shifted inverse on the principal submatrix away from one site. -/
def minorResolvent {n : ℕ} (x : UpperEntries n) (i : Fin n) (E η : ℝ) :
    Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} ℂ :=
  ((complexifiedMatrix x).submatrix Subtype.val Subtype.val -
    ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹

/-- `matrixidentities`: reciprocal diagonal Schur complement at nonzero height. -/
theorem inv_diagonalResolvent_eq_schur {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : η ≠ 0) :
    (diagonalResolvent x i E η)⁻¹ =
      complexifiedMatrix x i i - ((E : ℂ) + (η : ℂ) * Complex.I) -
        star (fun j : {a : Fin n // a ≠ i} => complexifiedMatrix x j i) ⬝ᵥ
          (minorResolvent x i E η *ᵥ fun j => complexifiedMatrix x j i) := by
  have hparam : RCLike.im ((E : ℂ) + (η : ℂ) * Complex.I) ≠ 0 := by
    simpa [Complex.mul_im] using hη
  rw [diagonalResolvent, resolventEntry_eq_inv_sub_scalar x i i E η hη]
  exact (complexifiedMatrix_isHermitian x).inv_inv_sub_smul_one_apply_self hparam i

/-- `matrixidentities`: exact Ward identity for a row in the spectral coordinates. -/
theorem resolventEntry_ward {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : η ≠ 0) :
    (∑ j, ‖resolventEntry x i j E η‖ ^ 2) = (diagonalResolvent x i E η).im / η := by
  have hparam : RCLike.im ((E : ℂ) + (η : ℂ) * Complex.I) ≠ 0 := by
    simpa [Complex.mul_im] using hη
  simp_rw [diagonalResolvent, resolventEntry_eq_inv_sub_scalar x _ _ E η hη]
  simpa [Complex.mul_im] using
    (complexifiedMatrix_isHermitian x).sum_norm_inv_sub_smul_one_apply_sq hparam i


/-- `matrixidentities`: the full resolvent has symmetric entries at a fixed spectral parameter. -/
theorem resolventEntry_symmetric {n : ℕ} (x : UpperEntries n) (i j : Fin n)
    (E η : ℝ) :
    resolventEntry x i j E η = resolventEntry x j i E η := by
  unfold resolventEntry
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm ((symmetricFill_isHermitian x).eigenvectorBasis k i)
    ((symmetricFill_isHermitian x).eigenvectorBasis k j)]

/-- `matrixidentities`: the full resolvent diagonal is in the upper half-plane. -/
theorem diagonalResolvent_im_pos {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) : 0 < (diagonalResolvent x i E η).im := by
  have hparam : 0 < RCLike.im ((E : ℂ) + (η : ℂ) * Complex.I) := by
    simpa [Complex.mul_im] using hη
  rw [diagonalResolvent, resolventEntry_eq_inv_sub_scalar x i i E η hη.ne']
  exact (complexifiedMatrix_isHermitian x).im_inv_sub_smul_one_apply_self_pos hparam i

/-- `matrixidentities`: eliminating one coordinate from a matrix inverse gives
the inverse of the principal block. -/
theorem inverse_principalComplement_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A R : Matrix ι ι ℂ) (hAR : A * R = 1) (i : ι) (hR : R i i ≠ 0)
    (j k : {a : ι // a ≠ i}) :
    (A.submatrix (fun a : {a : ι // a ≠ i} => a.val) Subtype.val)⁻¹ j k =
      R j k - R j i * (R i i)⁻¹ * R i k := by
  let B : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℂ :=
    A.submatrix Subtype.val Subtype.val
  let S : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℂ :=
    fun j k => R j k - R j i * (R i i)⁻¹ * R i k
  have hrow (j : {a : ι // a ≠ i}) (k : ι) :
      (∑ l : {a : ι // a ≠ i}, A j l * R l k) = (1 : Matrix ι ι ℂ) j k - A j i * R i k := by
    have h := congrArg (fun W : Matrix ι ι ℂ => W j k) hAR
    change (∑ l : ι, A j l * R l k) = (1 : Matrix ι ι ℂ) j k at h
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at h
    exact eq_sub_of_add_eq' h
  have hBS : B * S = 1 := by
    ext u v
    change (∑ l : {a : ι // a ≠ i}, A u l *
      (R l v - R l i * (R i i)⁻¹ * R i v)) = (1 : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℂ) u v
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hprod :
        (∑ l : {a : ι // a ≠ i}, A u l * (R l i * (R i i)⁻¹ * R i v)) =
          (∑ l : {a : ι // a ≠ i}, A u l * R l i) * (R i i)⁻¹ * R i v := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hprod, hrow u v, hrow u i, Matrix.one_apply_ne u.property]
    have hone : (1 : Matrix ι ι ℂ) u v =
        (1 : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℂ) u v := by simp [Matrix.one_apply, Subtype.ext_iff]
    rw [hone]
    field_simp [hR]
    ring
  exact congrArg (fun W : Matrix {a : ι // a ≠ i} {a : ι // a ≠ i} ℂ => W j k)
    (Matrix.inv_eq_right_inv hBS)

/-- `matrixidentities`: the leave-one-out resolvent entries are the full entries
minus a single outer product divided by the deleted-site diagonal. -/
theorem minorResolvent_apply_eq_sub {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (j k : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : 0 < η) :
    minorResolvent x i E η j k =
      resolventEntry x j k E η -
        resolventEntry x j i E η * (diagonalResolvent x i E η)⁻¹ * resolventEntry x i k E η := by
  have hR : diagonalResolvent x i E η ≠ 0 := by
    intro h
    have hpos := diagonalResolvent_im_pos x i E η hη
    simp [h] at hpos
  let R := Matrix.of (fun j k => resolventEntry x j k E η)
  have hA := shiftedMatrix_mul_resolvent x E η hη.ne'
  have h := inverse_principalComplement_apply (shiftedMatrix x E η) R hA i hR j k
  let e : {a : Fin n // a ≠ i} → Fin n := Subtype.val
  have hsub : (shiftedMatrix x E η).submatrix e e =
      (complexifiedMatrix x).submatrix e e - ((E : ℂ) + (η : ℂ) * Complex.I) • 1 := by
    rw [shiftedMatrix_eq_sub_scalar]
    ext u v
    simp [e, Matrix.one_apply, Subtype.ext_iff]
  change ((shiftedMatrix x E η).submatrix e e)⁻¹ j k = _ at h
  rw [hsub] at h
  exact h

/-- `rankperturbation`: a one-site deletion changes the sum of the absolute
diagonal resolvent differences over the active sites by at most `1 / η`. -/
theorem sum_norm_diagonal_minor_difference_le {n : ℕ} (x : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    (∑ j : {a : Fin n // a ≠ i},
      ‖diagonalResolvent x j E η - minorResolvent x i E η j j‖) ≤ 1 / η := by
  have hpos := diagonalResolvent_im_pos x i E η hη
  have hn : 0 < ‖diagonalResolvent x i E η‖ := hpos.trans_le (Complex.im_le_norm _)
  calc
    _ = (∑ j : {a : Fin n // a ≠ i}, ‖resolventEntry x i j E η‖ ^ 2) /
        ‖diagonalResolvent x i E η‖ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [minorResolvent_apply_eq_sub x i j j E η hη, diagonalResolvent, sub_sub_cancel,
        resolventEntry_symmetric x j i E η, norm_mul, norm_mul, norm_inv, pow_two]
      unfold diagonalResolvent
      ring
    _ ≤ (∑ j : Fin n, ‖resolventEntry x i j E η‖ ^ 2) /
        ‖diagonalResolvent x i E η‖ := by
      apply div_le_div_of_nonneg_right _ hn.le
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
      exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ 1 / η := by
      rw [resolventEntry_ward x i E η hη.ne']
      calc
        _ = ((diagonalResolvent x i E η).im / ‖diagonalResolvent x i E η‖) / η := by ring
        _ ≤ _ := div_le_div_of_nonneg_right ((div_le_one hn).mpr (Complex.im_le_norm _)) hη.le


/-- `matrixidentities`: the diagonal Schur complement as a finite quadratic sum. -/
theorem inv_diagonalResolvent_eq_sum_minor {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : η ≠ 0) :
    (diagonalResolvent x i E η)⁻¹ =
      complexifiedMatrix x i i - ((E : ℂ) + (η : ℂ) * Complex.I) -
        ∑ j : {a : Fin n // a ≠ i}, ∑ k : {a : Fin n // a ≠ i},
          complexifiedMatrix x i j * minorResolvent x i E η j k * complexifiedMatrix x k i := by
  rw [inv_diagonalResolvent_eq_schur x i E η hη]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, (complexifiedMatrix_isHermitian x).apply,
    Finset.mul_sum, mul_assoc]

/-- `matrixidentities`: Ward's identity on the true active minor. -/
theorem minorResolvent_ward {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (j : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : η ≠ 0) :
    (∑ k, ‖minorResolvent x i E η j k‖ ^ 2) = (minorResolvent x i E η j j).im / η := by
  have hparam : RCLike.im ((E : ℂ) + (η : ℂ) * Complex.I) ≠ 0 := by
    simpa [Complex.mul_im] using hη
  have hherm : ((complexifiedMatrix x).submatrix
      (fun a : {a : Fin n // a ≠ i} => a.val) Subtype.val).IsHermitian :=
    (complexifiedMatrix_isHermitian x).submatrix _
  simpa [minorResolvent, Complex.mul_im] using hherm.sum_norm_inv_sub_smul_one_apply_sq hparam j


/-- `Resolvent`: zero every row and column in a given set, keeping the size of the array. -/
def zeroSites {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n)) : UpperEntries n :=
  fun a => if a.1.1 ∈ S ∨ a.1.2 ∈ S then 0 else x a

@[simp] theorem symmetricFill_zeroSites {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (i j : Fin n) :
    symmetricFill (zeroSites x S) i j =
      if i ∈ S ∨ j ∈ S then 0 else symmetricFill x i j := by
  by_cases hij : i ≤ j
  · simp [symmetricFill, zeroSites, min_eq_left hij, max_eq_right hij]
  · have hji : j ≤ i := le_of_not_ge hij
    simp [symmetricFill, zeroSites, min_eq_right hji, max_eq_left hji, or_comm]

@[simp] theorem zeroSites_empty {n : ℕ} (x : UpperEntries n) : zeroSites x ∅ = x := by
  funext a
  simp [zeroSites]

theorem zeroSites_singleton_after {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n)) (i : Fin n) :
    zeroSites (zeroSites x S) {i} = zeroSites x (insert i S) := by
  funext a
  unfold zeroSites
  simp only [Finset.mem_singleton, Finset.mem_insert]
  split <;> split <;> simp_all

private theorem shiftedMatrix_zeroSites_apply_of_notMem {n : ℕ} (x : UpperEntries n)
    (S : Finset (Fin n)) (E η : ℝ) {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S) :
    shiftedMatrix (zeroSites x S) E η i j = shiftedMatrix x E η i j := by
  simp [shiftedMatrix, RingHom.mapMatrix_apply, hi, hj]

private theorem shiftedMatrix_zeroSites_apply_of_mem_left {n : ℕ} (x : UpperEntries n)
    (S : Finset (Fin n)) (E η : ℝ) {i : Fin n} (j : Fin n) (hi : i ∈ S) :
    shiftedMatrix (zeroSites x S) E η i j =
      if i = j then -((E : ℂ) + (η : ℂ) * Complex.I) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [shiftedMatrix, RingHom.mapMatrix_apply, hi]
  · simp [shiftedMatrix, RingHom.mapMatrix_apply, hi, hij]

private theorem shiftedMatrix_zeroSites_apply_of_mem_right {n : ℕ} (x : UpperEntries n)
    (S : Finset (Fin n)) (E η : ℝ) (i : Fin n) {j : Fin n} (hj : j ∈ S) :
    shiftedMatrix (zeroSites x S) E η i j =
      if i = j then -((E : ℂ) + (η : ℂ) * Complex.I) else 0 := by
  by_cases hij : i = j <;> simp [shiftedMatrix, RingHom.mapMatrix_apply, hj, hij]

/-- `Resolvent`: a padded-out site contributes only the diagonal pole `−1/z`. -/
theorem resolventEntry_zeroSites_of_mem {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (hη : η ≠ 0) {i : Fin n} (j : Fin n) (hi : i ∈ S) :
    resolventEntry (zeroSites x S) i j E η =
      if i = j then (-((E : ℂ) + (η : ℂ) * Complex.I))⁻¹ else 0 := by
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  have hz : -z ≠ 0 := by
    rw [neg_ne_zero]
    intro h
    exact hη (by simpa [z, Complex.mul_im] using congrArg Complex.im h)
  have h := congrArg (fun W : Matrix (Fin n) (Fin n) ℂ => W i j)
    (shiftedMatrix_mul_resolvent (zeroSites x S) E η hη)
  simp only [Matrix.mul_apply, Matrix.of_apply, shiftedMatrix_zeroSites_apply_of_mem_left x S E η _ hi] at h
  have hsingle :
      (∑ k : Fin n, (if i = k then -z else 0) * resolventEntry (zeroSites x S) k j E η) =
        -z * resolventEntry (zeroSites x S) i j E η := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · simp
  change (∑ k : Fin n, (if i = k then -z else 0) * resolventEntry (zeroSites x S) k j E η) =
    (1 : Matrix (Fin n) (Fin n) ℂ) i j at h
  rw [hsingle] at h
  calc
    _ = (-z * resolventEntry (zeroSites x S) i j E η) / (-z) := by
      rw [mul_comm, mul_div_cancel_right₀ _ hz]
    _ = _ := by rw [h]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, z, one_div]

/-- `matrixidentities`: the inverse of the true complement agrees with the
zero-padded resolvent on every pair of active sites. -/
theorem minorResolvent_apply_eq_padded {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (j k : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : η ≠ 0) :
    minorResolvent x i E η j k = resolventEntry (zeroSites x {i}) j k E η := by
  let e : {a : Fin n // a ≠ i} → Fin n := Subtype.val
  let A := (shiftedMatrix x E η).submatrix e e
  let R : Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} ℂ :=
    fun u v => resolventEntry (zeroSites x {i}) u v E η
  have hAR : A * R = 1 := by
    ext u v
    have h := congrArg (fun W : Matrix (Fin n) (Fin n) ℂ => W u v)
      (shiftedMatrix_mul_resolvent (zeroSites x {i}) E η hη)
    simp only [Matrix.mul_apply, Matrix.of_apply] at h
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
      shiftedMatrix_zeroSites_apply_of_mem_right x {i} E η _ (Finset.mem_singleton_self _),
      ite_eq_right u.property, zero_mul, zero_add] at h
    change (∑ l : {a : Fin n // a ≠ i}, shiftedMatrix x E η u l *
      resolventEntry (zeroSites x {i}) l v E η) = _
    have heq (l : {a : Fin n // a ≠ i}) :
        shiftedMatrix (zeroSites x {i}) E η u l = shiftedMatrix x E η u l :=
      shiftedMatrix_zeroSites_apply_of_notMem x {i} E η
        (by simpa using u.property) (by simpa using l.property)
    simp_rw [heq] at h
    simpa [Matrix.one_apply, Subtype.ext_iff] using h
  have hA : A = (complexifiedMatrix x).submatrix e e -
      ((E : ℂ) + (η : ℂ) * Complex.I) • 1 := by
    dsimp only [A]
    rw [shiftedMatrix_eq_sub_scalar]
    ext u v
    simp [e, Matrix.one_apply, Subtype.ext_iff]
  have h := congrArg (fun W : Matrix {a : Fin n // a ≠ i} {a : Fin n // a ≠ i} ℂ => W j k)
    (Matrix.inv_eq_right_inv hAR)
  rw [hA] at h
  exact h

/-- `matrixidentities`: only the active columns contribute to a retained row's Ward sum. -/
theorem resolventEntry_zeroSites_ward {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    {i : Fin n} (hi : i ∉ S) (E η : ℝ) (hη : η ≠ 0) :
    (∑ j : {a : Fin n // a ∉ S}, ‖resolventEntry (zeroSites x S) i j E η‖ ^ 2) =
      (diagonalResolvent (zeroSites x S) i E η).im / η := by
  have huniv : (Finset.univ : Finset {a : Fin n // a ∉ S}) =
      (Finset.univ : Finset (Fin n)).subtype (fun a => a ∉ S) := by
    ext j
    simp
  rw [huniv, Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := fun j : Fin n => j ∉ S) (fun j => ‖resolventEntry (zeroSites x S) i j E η‖ ^ 2)]
  refine (Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)).trans
    (resolventEntry_ward (zeroSites x S) i E η hη)
  have hjS : j ∈ S := by simpa using hj
  rw [resolventEntry_symmetric (zeroSites x S) i j E η, resolventEntry_zeroSites_of_mem x S E η hη i hjS]
  have hj' : j ≠ i := fun he => hi (he ▸ hjS)
  simp [hj']


/-- `gijeta`: every diagonal entry is bounded by the reciprocal spectral height. -/
theorem norm_diagonalResolvent_le_inv {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) :
    ‖diagonalResolvent x i E η‖ ≤ 1 / η := by
  have hpos : 0 < ‖diagonalResolvent x i E η‖ :=
    (diagonalResolvent_im_pos x i E η hη).trans_le (Complex.im_le_norm _)
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Fin n => ‖resolventEntry x i j E η‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [resolventEntry_ward x i E η hη.ne'] at h
  change ‖diagonalResolvent x i E η‖ ^ 2 ≤ _ at h
  apply (le_div_iff₀ hη).2
  apply (mul_le_mul_iff_left₀ hpos).1
  rw [one_mul, mul_right_comm, ← pow_two]
  exact ((le_div_iff₀ hη).1 h).trans (Complex.im_le_norm _)

private theorem sum_subtype_univ_eq_sum_filter {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    (p : ι → Prop) [DecidablePred p] (f : ι → A) :
    (∑ j : {a // p a}, f j) = ∑ j ∈ Finset.univ.filter p, f j := by
  have h : (Finset.univ : Finset {a // p a}) = (Finset.univ : Finset ι).subtype p := by
    ext j
    simp
  rw [h, Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := p) f]

private theorem telescoping_sum_norm_minor_difference_le {n : ℕ} (x : UpperEntries n)
    (S : Finset (Fin n)) (i : Fin n) (E η : ℝ) (hη : 0 < η) :
    (∑ j ∈ Finset.univ.filter (fun j => j ∉ insert i S),
      ‖diagonalResolvent (zeroSites x S) j E η -
        diagonalResolvent (zeroSites x (insert i S)) j E η‖) ≤ 1 / η := by
  have h := sum_norm_diagonal_minor_difference_le (zeroSites x S) i E η hη
  have hminor (j : {a : Fin n // a ≠ i}) :
      minorResolvent (zeroSites x S) i E η j j =
        diagonalResolvent (zeroSites x (insert i S)) j E η := by
    rw [minorResolvent_apply_eq_padded (zeroSites x S) i j j E η hη.ne',
      zeroSites_singleton_after]
    rfl
  simp_rw [hminor] at h
  let f (j : Fin n) : ℝ :=
    ‖diagonalResolvent (zeroSites x S) j E η -
      diagonalResolvent (zeroSites x (insert i S)) j E η‖
  change (∑ j : {a : Fin n // a ≠ i}, f j) ≤ _ at h
  rw [sum_subtype_univ_eq_sum_filter (fun j : Fin n => j ≠ i) f] at h
  refine (Finset.sum_le_sum_of_subset_of_nonneg (f := f) ?_ (fun _ _ _ => norm_nonneg _)).trans h
  intro j hj
  have hn : j ∉ insert i S := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hn (Finset.mem_insert.mpr (.inl he))⟩

/-- `activetracedifference`: the sum of diagonal entries over the retained sites. -/
def activeTraceSum {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ∉ S), diagonalResolvent (zeroSites x S) j E η

private theorem norm_activeTraceSum_sub_insert_le {n : ℕ} (x : UpperEntries n)
    (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) (E η : ℝ) (hη : 0 < η) :
    ‖activeTraceSum x S E η - activeTraceSum x (insert i S) E η‖ ≤ 2 / η := by
  let T := Finset.univ.filter (fun j : Fin n => j ∉ insert i S)
  have hreindex : (Finset.univ.filter fun j : Fin n => j ∉ S) = insert i T := by
    ext j
    by_cases hj : j = i
    · simpa [T, hj] using hi
    · simp [T, hj]
  have hiT : i ∉ T := by simp [T]
  have hsum := telescoping_sum_norm_minor_difference_le x S i E η hη
  have hdiag := norm_diagonalResolvent_le_inv (zeroSites x S) i E η hη
  unfold activeTraceSum
  rw [hreindex, Finset.sum_insert hiT]
  change ‖(diagonalResolvent (zeroSites x S) i E η + ∑ j ∈ T, _) - (∑ j ∈ T, _)‖ ≤ _
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ‖diagonalResolvent (zeroSites x S) i E η‖ +
        ∑ j ∈ T, ‖diagonalResolvent (zeroSites x S) j E η -
          diagonalResolvent (zeroSites x (insert i S)) j E η‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ 1 / η + 1 / η := add_le_add hdiag hsum
    _ = 2 / η := by ring

/-- `activetracedifference`: the active trace, normalized by the original size. -/
def activeTraceResolvent {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n)) (E η : ℝ) : ℂ :=
  activeTraceSum x S E η / (n : ℂ)

/-- `activetracedifference`: the original normalized trace differs from the
active trace by at most twice the number of deleted sites divided by `n η`. -/
theorem norm_traceResolvent_sub_active_le {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    (S : Finset (Fin n)) (E η : ℝ) (hη : 0 < η) :
    ‖traceResolvent x E η - activeTraceResolvent x S E η‖ ≤
      2 * (S.card : ℝ) / ((n : ℝ) * η) := by
  have hsum : ‖activeTraceSum x ∅ E η - activeTraceSum x S E η‖ ≤
      2 * (S.card : ℝ) / η := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      calc
        _ ≤ ‖activeTraceSum x ∅ E η - activeTraceSum x S E η‖ +
            ‖activeTraceSum x S E η - activeTraceSum x (insert i S) E η‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le
            (activeTraceSum x ∅ E η - activeTraceSum x S E η)
            (activeTraceSum x S E η - activeTraceSum x (insert i S) E η)
        _ ≤ 2 * (S.card : ℝ) / η + 2 / η :=
          add_le_add ih (norm_activeTraceSum_sub_insert_le x S hi E η hη)
        _ = _ := by rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]; ring
  have htrace : traceResolvent x E η = activeTraceSum x ∅ E η / (n : ℂ) := by
    simp [traceResolvent, activeTraceSum]
  rw [htrace, activeTraceResolvent, ← sub_div, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (2 * (S.card : ℝ) / η) / (n : ℝ) :=
      div_le_div_of_nonneg_right hsum (Nat.cast_pos.mpr hn).le
    _ = _ := by ring


private def singletonDiagonalDifference {n : ℕ} (x : UpperEntries n) (i j : Fin n) (E η : ℝ) : ℝ :=
  ‖diagonalResolvent x j E η - diagonalResolvent (zeroSites x {i}) j E η‖

private theorem singletonDiagonalDifference_le {n : ℕ} (x : UpperEntries n) (i j : Fin n)
    (E η : ℝ) (hη : 0 < η) :
    singletonDiagonalDifference x i j E η ≤ 2 / η := by
  unfold singletonDiagonalDifference
  exact (norm_sub_le _ _).trans ((add_le_add
    (norm_diagonalResolvent_le_inv x j E η hη)
    (norm_diagonalResolvent_le_inv (zeroSites x {i}) j E η hη)).trans_eq (by ring))

private theorem sum_singletonDiagonalDifference_le {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η : ℝ) (hη : 0 < η) :
    (∑ j, singletonDiagonalDifference x i j E η) ≤ 3 / η := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  have h := sum_norm_diagonal_minor_difference_le x i E η hη
  have hminor (j : {a : Fin n // a ≠ i}) :
      minorResolvent x i E η j j = diagonalResolvent (zeroSites x {i}) j E η :=
    minorResolvent_apply_eq_padded x i j j E η hη.ne'
  simp_rw [hminor] at h
  exact (add_le_add (singletonDiagonalDifference_le x i i E η hη) h).trans_eq (by ring)

/-- `rankperturbation`: averaged powers of the zero-padded single-deletion difference
in the concave range. -/
theorem average_rpow_diagonal_zeroSite_sub_le {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η r : ℝ) (hη : 0 < η) (hr : 0 < r) (hr₁ : r ≤ 1) :
    (∑ j, ‖diagonalResolvent x j E η - diagonalResolvent (zeroSites x {i}) j E η‖ ^ r) /
        (n : ℝ) ≤ 4 / ((n : ℝ) * η) ^ r := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  let d (j : Fin n) := singletonDiagonalDifference x i j E η
  let w (_j : Fin n) := (n : ℝ)⁻¹
  have hweight : (∑ j : Fin n, w j) = 1 := by
    simp [w, nsmul_eq_mul, hN.ne']
  have hJ := (Real.concaveOn_rpow hr.le hr₁).le_map_sum (t := Finset.univ) (w := w) (p := d)
    (fun _ _ => inv_nonneg.mpr hN.le) hweight (fun j _ => norm_nonneg _)
  have hAvg : (∑ j, d j) / (n : ℝ) ≤ 3 / ((n : ℝ) * η) := by
    have h := div_le_div_of_nonneg_right (sum_singletonDiagonalDifference_le x i E η hη) hN.le
    convert h using 1; ring
  change (∑ j, d j ^ r) / (n : ℝ) ≤ _
  calc
    _ ≤ ((∑ j, d j) / (n : ℝ)) ^ r := by
      simpa only [w, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using hJ
    _ ≤ (3 / ((n : ℝ) * η)) ^ r :=
      Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hN.le) hAvg hr.le
    _ ≤ 4 / ((n : ℝ) * η) ^ r := by
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg hN.le hη.le)]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (mul_nonneg hN.le hη.le) _)
      calc
        (3 : ℝ) ^ r ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr₁
        _ ≤ 4 := by norm_num

/-- `rankperturbation2`: averaged powers of the zero-padded single-deletion difference
in the range `1 ≤ r ≤ 2`. -/
theorem average_rpow_diagonal_zeroSite_sub_le_large {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (E η r : ℝ) (hη : 0 < η) (hr₁ : 1 ≤ r) (hr₂ : r ≤ 2) :
    (∑ j, ‖diagonalResolvent x j E η - diagonalResolvent (zeroSites x {i}) j E η‖ ^ r) /
        (n : ℝ) ≤ 8 / ((n : ℝ) * η ^ r) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  let d (j : Fin n) := singletonDiagonalDifference x i j E η
  let L : ℝ := 2 / η
  have hL : 0 < L := div_pos (by norm_num) hη
  have hp : 0 ≤ r - 1 := sub_nonneg.mpr hr₁
  have hterm (j : Fin n) : d j ^ r ≤ L ^ (r-1) * d j := by
    by_cases hj : d j = 0
    · simp [hj, Real.zero_rpow (by linarith : r ≠ 0)]
    · have hd : 0 < d j := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hj)
      calc
        d j ^ r = d j ^ (r-1) * d j := by
          simpa only [sub_add_cancel, Real.rpow_one] using Real.rpow_add hd (r - 1) 1
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hd.le (singletonDiagonalDifference_le x i j E η hη) hp) hd.le
  have hpow : L ^ (r-1) ≤ 2 / η ^ (r-1) := by
    unfold L
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hη.le]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hη.le _)
    calc
      (2 : ℝ) ^ (r-1) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_one _
  change (∑ j, d j ^ r) / (n : ℝ) ≤ _
  calc
    _ ≤ (∑ j, L ^ (r-1) * d j) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hterm j) hN.le
    _ = L ^ (r-1) * (∑ j, d j) / (n : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (2 / η ^ (r-1)) * (3 / η) / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN.le
      exact mul_le_mul hpow (sum_singletonDiagonalDifference_le x i E η hη)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = 6 / ((n : ℝ) * η ^ r) := by
      have he : η ^ (r-1) * η = η ^ r := by
        conv_lhs => rhs; rw [← Real.rpow_one η]
        rw [← Real.rpow_add hη]
        congr 1
        ring
      calc
        _ = 6 / ((n : ℝ) * (η ^ (r-1) * η)) := by ring
        _ = _ := by rw [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)


/-- `fgjjnear`: if two arrays agree on the complement of one site, the sum of
their absolute diagonal-resolvent differences is at most `4 / η`. -/
theorem sum_norm_diagonal_sub_le_of_same_minor {n : ℕ} (x y : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (hxy : ∀ j k : Fin n, j ≠ i → k ≠ i → symmetricFill x j k = symmetricFill y j k) :
    (∑ j, ‖diagonalResolvent x j E η - diagonalResolvent y j E η‖) ≤ 4 / η := by
  let e : {a : Fin n // a ≠ i} → Fin n := Subtype.val
  have hb : (complexifiedMatrix x).submatrix e e = (complexifiedMatrix y).submatrix e e := by
    ext j k
    change (↑(symmetricFill x j k) : ℂ) = ↑(symmetricFill y j k)
    rw [hxy j k j.property k.property]
  have hminor : minorResolvent x i E η = minorResolvent y i E η := by
    unfold minorResolvent
    change ((complexifiedMatrix x).submatrix e e - _)⁻¹ =
      ((complexifiedMatrix y).submatrix e e - _)⁻¹
    rw [hb]
  have hactive :
      (∑ j : {a : Fin n // a ≠ i},
        ‖diagonalResolvent x j E η - diagonalResolvent y j E η‖) ≤ 1 / η + 1 / η := by
    calc
      _ ≤ ∑ j : {a : Fin n // a ≠ i},
          (‖diagonalResolvent x j E η - minorResolvent x i E η j j‖ +
           ‖diagonalResolvent y j E η - minorResolvent y i E η j j‖) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← hminor]
        have ht := norm_add_le (diagonalResolvent x j E η - minorResolvent x i E η j j)
          (minorResolvent x i E η j j - diagonalResolvent y j E η)
        rw [sub_add_sub_cancel, norm_sub_rev (minorResolvent x i E η j j)
          (diagonalResolvent y j E η)] at ht
        exact ht
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (sum_norm_diagonal_minor_difference_le x i E η hη)
          (sum_norm_diagonal_minor_difference_le y i E η hη)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (norm_diagonalResolvent_le_inv x i E η hη) (norm_diagonalResolvent_le_inv y i E η hη)))
    hactive).trans_eq (by ring)

/-- `fgjjnear`: the deterministic sensitivity of a sum of Lipschitz tests
under replacement of a single independent row-and-column block. -/
theorem norm_sum_diagonal_test_sub_le_of_same_minor
    {n : ℕ} {V : Type*} [SeminormedAddCommGroup V] (x y : UpperEntries n)
    (i : Fin n) (E η : ℝ) (hη : 0 < η) {F : ℂ → V} {L : NNReal} (hF : LipschitzWith L F)
    (hxy : ∀ j k : Fin n, j ≠ i → k ≠ i → symmetricFill x j k = symmetricFill y j k) :
    ‖(∑ j, F (diagonalResolvent x j E η)) - (∑ j, F (diagonalResolvent y j E η))‖ ≤
      (L : ℝ) * (4 / η) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖F (diagonalResolvent x j E η) - F (diagonalResolvent y j E η)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ((L : ℝ) * ‖diagonalResolvent x j E η - diagonalResolvent y j E η‖) :=
      Finset.sum_le_sum fun j _ => LipschitzWith.norm_sub_le hF _ _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_norm_diagonal_sub_le_of_same_minor x y i E η hη hxy) L.coe_nonneg


/-- `siui`: the entrywise imaginary part of a real symmetric resolvent is positive semidefinite. -/
theorem posSemidef_im_resolvent {n : ℕ} (x : UpperEntries n) (E η : ℝ) (hη : 0 < η) :
    (Matrix.of (fun i j => (resolventEntry x i j E η).im) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
  let U : Matrix (Fin n) (Fin n) ℝ :=
    fun i k => (symmetricFill_isHermitian x).eigenvectorBasis k i
  let d (k : Fin n) : ℝ := η / Complex.normSq
    ((eigenvalue x k : ℂ) - (E : ℂ) - (η : ℂ) * Complex.I)
  have hd : (Matrix.diagonal d).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ => div_nonneg hη.le (Complex.normSq_nonneg _)
  convert hd.mul_mul_conjTranspose_same U using 1
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, resolventEntry, Complex.im_sum, Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, star_trivial]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [U, d]
  rw [Complex.div_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.sub_im, Complex.mul_im,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, sub_zero, zero_sub,
    zero_mul, zero_div]
  ring

/-- `siui`: the retained imaginary resolvent block is positive semidefinite. -/
theorem posSemidef_im_active_resolvent {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (hη : 0 < η) :
    (Matrix.of (fun i j : {a : Fin n // a ∉ S} =>
      (resolventEntry (zeroSites x S) i j E η).im)).PosSemidef := by
  exact (posSemidef_im_resolvent (zeroSites x S) E η hη).submatrix
    (fun i : {a : Fin n // a ∉ S} => i.val)

/-- `lambda3`, `stestimate`: the squared entries of the active imaginary
resolvent are bounded by its unnormalized imaginary trace divided by the height. -/
theorem sum_sq_im_active_resolvent_le {n : ℕ} (x : UpperEntries n) (S : Finset (Fin n))
    (E η : ℝ) (hη : 0 < η) :
    (∑ i : {a : Fin n // a ∉ S}, ∑ j : {a : Fin n // a ∉ S},
      (resolventEntry (zeroSites x S) i j E η).im ^ 2) ≤ (activeTraceSum x S E η).im / η := by
  have h (i : {a : Fin n // a ∉ S}) :
      (∑ j : {a : Fin n // a ∉ S}, (resolventEntry (zeroSites x S) i j E η).im ^ 2) ≤
        (diagonalResolvent (zeroSites x S) i E η).im / η := by
    rw [← resolventEntry_zeroSites_ward x S i.property E η hη.ne']
    apply Finset.sum_le_sum
    intro j _
    let z := resolventEntry (zeroSites x S) i j E η
    change z.im ^ 2 ≤ ‖z‖ ^ 2
    calc
      _ = |z.im| ^ 2 := (sq_abs _).symm
      _ ≤ _ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (Complex.abs_im_le_norm _)
  calc
    _ ≤ ∑ i : {a : Fin n // a ∉ S}, (diagonalResolvent (zeroSites x S) i E η).im / η :=
      Finset.sum_le_sum fun i _ => h i
    _ = _ := by
      rw [← Finset.sum_div,
        sum_subtype_univ_eq_sum_filter (fun i : Fin n => i ∉ S)
          (fun i => (diagonalResolvent (zeroSites x S) i E η).im)]
      simp only [activeTraceSum, Complex.im_sum]


/-- `matrixidentities`: the off-diagonal column in the Schur complement formula. -/
theorem resolventEntry_column_eq_minor_mulVec {n : ℕ} (x : UpperEntries n) (i : Fin n)
    (j : {a : Fin n // a ≠ i}) (E η : ℝ) (hη : η ≠ 0) :
    resolventEntry x j i E η =
      -(diagonalResolvent x i E η) *
        (minorResolvent x i E η *ᵥ fun k => complexifiedMatrix x k i) j := by
  let e : {a : Fin n // a ≠ i} → Fin n := Subtype.val
  let A := (shiftedMatrix x E η).submatrix e e
  let c (k : {a : Fin n // a ≠ i}) := resolventEntry x k i E η
  let v (k : {a : Fin n // a ≠ i}) := complexifiedMatrix x k i
  let r := diagonalResolvent x i E η
  have hcol : A *ᵥ c = (-r) • v := by
    funext k
    have h := congrArg (fun W : Matrix (Fin n) (Fin n) ℂ => W k i)
      (shiftedMatrix_mul_resolvent x E η hη)
    simp only [Matrix.mul_apply, Matrix.of_apply] at h
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Matrix.one_apply_ne k.property] at h
    have hki : shiftedMatrix x E η k i = v k := by
      rw [shiftedMatrix_eq_sub_scalar]
      simp [v, k.property]
    rw [hki] at h
    change (∑ l : {a : Fin n // a ≠ i}, shiftedMatrix x E η k l * resolventEntry x l i E η) =
      -r * v k
    have hh := eq_neg_of_add_eq_zero_right h
    simpa [r, diagonalResolvent, mul_comm] using hh
  have hsub :
      A = (complexifiedMatrix x).submatrix e e - ((E : ℂ) + (η : ℂ) * Complex.I) • 1 := by
    exact shiftedMatrix_submatrix_eq_sub_scalar x e Subtype.val_injective E η
  have hA : IsUnit A := by
    rw [hsub]
    have hh := (complexifiedMatrix_isHermitian x).submatrix e
    exact hh.isUnit_sub_smul_one_of_im_ne_zero (by simpa [Complex.mul_im] using hη)
  have hinv : minorResolvent x i E η = A⁻¹ := by
    rw [hsub]
    rfl
  have hc : c = (-r) • (minorResolvent x i E η *ᵥ v) := by
    rw [hinv, ← Matrix.mulVec_smul, ← hcol, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hA), Matrix.one_mulVec]
  exact congrFun hc j


open scoped Matrix.Norms.L2Operator in
/-- `rijrijestimate`: the entrywise resolvent increment for arbitrary upper-half-plane parameters. -/
theorem norm_resolventEntry_sub_le_spectral {n : ℕ}
    (x : UpperEntries n) (i j : Fin n) (E E' η η' : ℝ) (hη : 0 < η) (hη' : 0 < η') :
    ‖resolventEntry x i j E η - resolventEntry x i j E' η'‖ ≤
      ‖((E : ℂ) + (η : ℂ) * Complex.I) - ((E' : ℂ) + (η' : ℂ) * Complex.I)‖ / (η * η') := by
  let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  let w : ℂ := (E' : ℂ) + (η' : ℂ) * Complex.I
  let A := complexifiedMatrix x
  let G := (A - z • 1)⁻¹
  let R := (A - w • 1)⁻¹
  have hz : RCLike.im z = η := by simp [z, Complex.mul_im]
  have hw : RCLike.im w = η' := by simp [w, Complex.mul_im]
  have hzr : RCLike.im z ≠ 0 := hz ▸ hη.ne'
  have hwr : RCLike.im w ≠ 0 := hw ▸ hη'.ne'
  have hA := complexifiedMatrix_isHermitian x
  have hG : ‖G‖ ≤ η⁻¹ := by
    simpa [G, A, hz, abs_of_pos hη] using hA.l2_opNorm_inv_sub_smul_one_le hzr
  have hR : ‖R‖ ≤ η'⁻¹ := by
    simpa [R, A, hw, abs_of_pos hη'] using hA.l2_opNorm_inv_sub_smul_one_le hwr
  have hGR : G - R = (z - w) • (G * R) :=
    hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq hzr hwr
  rw [resolventEntry_eq_inv_sub_scalar x i j E η hη.ne',
    resolventEntry_eq_inv_sub_scalar x i j E' η' hη'.ne']
  change ‖(G - R) i j‖ ≤ ‖z - w‖ / (η * η')
  calc
    _ ≤ ‖G-R‖ := Matrix.norm_apply_le_l2_opNorm (G-R) i j
    _ = ‖z-w‖ * ‖G*R‖ := by rw [hGR, norm_smul]
    _ ≤ ‖z-w‖ * (η⁻¹ * η'⁻¹) := by
      exact mul_le_mul_of_nonneg_left ((norm_mul_le G R).trans
        (mul_le_mul hG hR (norm_nonneg _) (inv_nonneg.mpr hη.le))) (norm_nonneg _)
    _ = _ := by ring

end LevyProbe
