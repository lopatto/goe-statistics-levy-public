module

public import Reduction.Eigenvectors
import Mathlib.Data.Matrix.Basis

/-! The exact one-site comparison identity, including diagonal updates. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- `l:RUresolvent`: add a real increment to one upper-coordinate entry. -/
def addAtSite {n : ℕ} (x : UpperEntries n) (k : UpperIndex n) (h : ℝ) : UpperEntries n :=
  fun j => x j + if j = k then h else 0

/-- `l:RUresolvent`: the real symmetric update carrier, complexified for the
resolvent. A diagonal update has one nonzero entry. -/
def siteMatrix {n : ℕ} (k : UpperIndex n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩ :
    UpperIndex n) = k then 1 else 0

private theorem reflectedIndex_eq_iff {n : ℕ} (k : UpperIndex n) (i j : Fin n) :
    (⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩ : UpperIndex n) = k ↔
      (i = k.1.1 ∧ j = k.1.2) ∨ (i = k.1.2 ∧ j = k.1.1) := by
  constructor
  · intro h
    have h₁ := congrArg (fun ij : UpperIndex n => ij.1.1) h
    have h₂ := congrArg (fun ij : UpperIndex n => ij.1.2) h
    rcases le_total i j with hij | hji
    · exact Or.inl ⟨by simpa [min_eq_left hij] using h₁, by simpa [max_eq_right hij] using h₂⟩
    · exact Or.inr ⟨by simpa [max_eq_left hji] using h₂, by simpa [min_eq_right hji] using h₁⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · apply Subtype.ext
      simp only [min_eq_left k.2, max_eq_right k.2, Prod.mk.eta]
    · apply Subtype.ext
      simp only [min_eq_right k.2, max_eq_left k.2, Prod.mk.eta]

private theorem siteMatrix_eq_single {n : ℕ} (k : UpperIndex n) :
    siteMatrix k = Matrix.single k.1.1 k.1.2 1 +
      if k.1.1 = k.1.2 then 0 else Matrix.single k.1.2 k.1.1 1 := by
  classical
  ext i j
  have hflip (p q : Fin n) : (p = i ∧ q = j) ↔ (i = p ∧ j = q) :=
    ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩
  simp only [siteMatrix, reflectedIndex_eq_iff, Matrix.add_apply]
  by_cases hk : k.1.1 = k.1.2
  · simp [hk, Matrix.single_apply, hflip]
  · by_cases h₁ : i = k.1.1 ∧ j = k.1.2
    · have h₂ : ¬ (i = k.1.2 ∧ j = k.1.1) :=
        fun h => hk (h₁.1.symm.trans h.1)
      simp [h₁, h₂, hk, Matrix.single_apply, hflip]
    · by_cases h₂ : i = k.1.2 ∧ j = k.1.1
      · simp [h₁, h₂, hk, Matrix.single_apply, hflip]
      · simp [h₁, h₂, hk, Matrix.single_apply, hflip]

/-- `l:RUresolvent`: multiplication through a site matrix has at most two
summands, with the reverse term absent on the diagonal. -/
theorem mul_siteMatrix_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (k : UpperIndex n) (i j : Fin n) :
    (A * siteMatrix k * B) i j = A i k.1.1 * B k.1.2 j +
      if k.1.1 = k.1.2 then 0 else A i k.1.2 * B k.1.1 j := by
  classical
  have hsingle (p q : Fin n) : (A * Matrix.single p q (1 : ℂ) * B : Matrix (Fin n) (Fin n) ℂ) i j = A i p * B q j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · rw [Matrix.mul_single_apply_same, mul_one]
    · intro l _ hl
      rw [Matrix.mul_single_apply_of_ne (1 : ℂ) p q i l hl A, zero_mul]
    · simp
  by_cases hk : k.1.1 = k.1.2
  · simp [siteMatrix_eq_single, hk, hsingle]
  · simp [siteMatrix_eq_single, hk, Matrix.mul_add, Matrix.add_mul, hsingle]

private theorem shiftedMatrix_addAtSite {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (h E η : ℝ) :
    shiftedMatrix (addAtSite x k h) E η = shiftedMatrix x E η + (h : ℂ) • siteMatrix k := by
  ext i j
  let ij : UpperIndex n := ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩
  let d : ℂ := (Matrix.diagonal (fun _ : Fin n => (E : ℂ) + (η : ℂ) * Complex.I)) i j
  change ((x ij + (if ij = k then h else 0) : ℝ) : ℂ) - d =
    (x ij : ℂ) - d + (h : ℂ) * (if ij = k then 1 else 0)
  by_cases ht : ij = k <;> simp [ht] <;> ring

/-- `l:RUresolvent`: the matrix with the spectral resolvent entries. -/
def resolventMatrix {n : ℕ} (x : UpperEntries n) (E η : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => resolventEntry x i j E η

private theorem resolvent_mul_shiftedMatrix {n : ℕ} (x : UpperEntries n) (E η : ℝ)
    (hη : η ≠ 0) : resolventMatrix x E η * shiftedMatrix x E η = 1 := by
  unfold resolventMatrix
  rw [matrixOf_resolventEntry_eq_inv x E η hη]
  apply Matrix.nonsing_inv_mul
  rw [isUnit_iff_ne_zero]
  intro hdet
  have h := congrArg Matrix.det (shiftedMatrix_mul_resolvent x E η hη)
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h
  exact zero_ne_one h

/-- `l:RUresolvent`: the exact one-site resolvent comparison, with the sign
corresponding to adding the increment to the real matrix entry. -/
theorem resolventMatrix_addAtSite_sub {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (h E η : ℝ) (hη : η ≠ 0) :
    resolventMatrix (addAtSite x k h) E η - resolventMatrix x E η =
      -(h : ℂ) • (resolventMatrix x E η * siteMatrix k * resolventMatrix (addAtSite x k h) E η) := by
  let G := resolventMatrix x E η
  let R := resolventMatrix (addAtSite x k h) E η
  let A := shiftedMatrix x E η
  let B := shiftedMatrix (addAtSite x k h) E η
  have hGA : G * A = 1 := resolvent_mul_shiftedMatrix x E η hη
  have hBR : B * R = 1 := shiftedMatrix_mul_resolvent (addAtSite x k h) E η hη
  have hdiff : A - B = -(h : ℂ) • siteMatrix k := by
    dsimp [A,B]
    rw [shiftedMatrix_addAtSite, sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
  calc
    R - G = (G * A) * R - G * (B * R) := by rw [hGA, hBR, one_mul, mul_one]
    _ = G * (A - B) * R := by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc G B]
    _ = _ := by rw [hdiff, Matrix.mul_smul, Matrix.smul_mul]

private theorem norm_mul_siteMatrix_mul_apply_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (k : UpperIndex n) (i j : Fin n) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hA : ∀ i j, ‖A i j‖ ≤ P) (hB : ∀ i j, ‖B i j‖ ≤ Q) :
    ‖(A * siteMatrix k * B) i j‖ ≤ 2 * P * Q := by
  rw [mul_siteMatrix_mul_apply]
  have hterm (p q : Fin n) : ‖A i p * B q j‖ ≤ P*Q := by
    rw [norm_mul]
    exact mul_le_mul (hA i p) (hB q j) (norm_nonneg _) hP
  have hterm' : ‖if k.1.1 = k.1.2 then 0 else A i k.1.2 * B k.1.1 j‖ ≤ P*Q := by
    split
    · simpa using mul_nonneg hP hQ
    · exact hterm _ _
  exact (norm_add_le _ _).trans ((add_le_add (hterm _ _) hterm').trans_eq (by ring))

/-- `l:RUresolvent`: a small symmetric site update preserves the entry bound
and gives the stated quadratic bound on every entry increment. -/
theorem resolventEntry_addAtSite_bounds {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (h E η B : ℝ) (hη : η ≠ 0) (hB : 0 ≤ B)
    (hsmall : 2 * |h| * B ≤ 1/2) (hG : ∀ i j, ‖resolventEntry x i j E η‖ ≤ B) :
    (∀ i j, ‖resolventEntry (addAtSite x k h) i j E η‖ ≤ 2*B) ∧
    (∀ i j, ‖resolventEntry (addAtSite x k h) i j E η - resolventEntry x i j E η‖ ≤ 4*|h| *B^2) := by
  classical
  let G := resolventMatrix x E η
  let R := resolventMatrix (addAtSite x k h) E η
  let _ : Nonempty (Fin n) := ⟨k.1.1⟩
  let M := Finset.univ.sup' Finset.univ_nonempty
    (fun ij : Fin n × Fin n => ‖R ij.1 ij.2‖)
  have hR (i j : Fin n) : ‖R i j‖ ≤ M :=
    Finset.le_sup' (fun ij : Fin n × Fin n => ‖R ij.1 ij.2‖)
      (Finset.mem_univ (i,j))
  have hM : 0 ≤ M := (norm_nonneg (R k.1.1 k.1.1)).trans (hR _ _)
  have hinc (i j : Fin n) : ‖R i j - G i j‖ ≤ |h| * (2*B*M) := by
    have heq : R i j - G i j = -(h : ℂ) * (G * siteMatrix k * R) i j := by
      have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j)
        (resolventMatrix_addAtSite_sub x k h E η hη)
      simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hh
    rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_mul_siteMatrix_mul_apply_le G R k i j hB hM hG hR)
      (abs_nonneg _)
  have hMle : M ≤ B + |h| *(2*B*M) := by
    apply (Finset.sup'_le_iff _ _).2
    intro ij _
    have h := norm_add_le (R ij.1 ij.2 - G ij.1 ij.2) (G ij.1 ij.2)
    rw [sub_add_cancel] at h
    have hg : ‖G ij.1 ij.2‖ ≤ B := hG ij.1 ij.2
    exact h.trans ((add_le_add (hinc ij.1 ij.2) hg).trans_eq (add_comm _ _))
  have htwo : M ≤ 2*B := by
    nlinarith only [hMle, mul_le_mul_of_nonneg_right hsmall hM]
  refine ⟨fun i j => (hR i j).trans htwo, fun i j => (hinc i j).trans ?_⟩
  have hBound := mul_le_mul_of_nonneg_left htwo
    (mul_nonneg (abs_nonneg h) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB))
  nlinarith only [hBound]

private theorem finite_resolvent_expansion {A : Type*} [Semiring A] {G R U : A}
    (h : R = G + U * R) (m : ℕ) :
    R = (∑ k ∈ Finset.range m, U^k * G) + U^m * R := by
  induction m with
  | zero => simp
  | succ m hm =>
    calc
      R = (∑ k ∈ Finset.range m, U^k * G) + U^m * R := hm
      _ = (∑ k ∈ Finset.range m, U^k * G) + U^m * (G + U * R) := by rw [← h]
      _ = _ := by rw [Finset.sum_range_succ, mul_add, add_assoc, pow_succ, mul_assoc]

/-- `l:RUresolvent`, `l:final1`: finite expansion to any order, with the
final resolvent retained in the exact remainder. -/
theorem resolventMatrix_addAtSite_expand {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (h E η : ℝ) (hη : η ≠ 0) (m : ℕ) :
    let G := resolventMatrix x E η
    let R := resolventMatrix (addAtSite x k h) E η
    let U := (-(h : ℂ)) • (G * siteMatrix k)
    R = (∑ j ∈ Finset.range m, U^j * G) + U^m * R := by
  intro G R U
  apply finite_resolvent_expansion _ m
  have hstep := resolventMatrix_addAtSite_sub x k h E η hη
  change R - G = -(h : ℂ) • (G * siteMatrix k * R) at hstep
  have hh : U * R = -(h : ℂ) • (G * siteMatrix k * R) := Matrix.smul_mul ..
  rw [hh, ← hstep]
  abel

theorem norm_sitePower_apply_le {n : ℕ} (G V : Matrix (Fin n) (Fin n) ℂ)
    (k : UpperIndex n) (h : ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hG : ∀ i j, ‖G i j‖ ≤ B) (hV : ∀ i j, ‖V i j‖ ≤ C) (m : ℕ) :
    let U := (-(h : ℂ)) • (G * siteMatrix k)
    ∀ i j, ‖(U^m * V) i j‖ ≤ (2*|h| * B)^m * C := by
  intro U
  induction m with
  | zero => simpa using hV
  | succ m hm =>
    intro i j
    rw [pow_succ', mul_assoc]
    have hU : U * (U^m * V) = (-(h : ℂ)) • (G * siteMatrix k * (U^m * V)) :=
      Matrix.smul_mul ..
    rw [hU, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hcoef : 0 ≤ 2*|h| * B := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg h)) hB
    have hpow : 0 ≤ (2*|h| * B)^m * C := mul_nonneg (pow_nonneg hcoef _) hC
    calc
      _ ≤ |h| * (2 * B * ((2*|h| * B)^m * C)) :=
        mul_le_mul_of_nonneg_left (norm_mul_siteMatrix_mul_apply_le G (U^m * V) k i j hB hpow hG hm)
          (abs_nonneg h)
      _ = _ := by rw [pow_succ]; ring

/-- `l:RUresolvent`: a coefficient of order m is bounded using only the
two affected rows and columns at each insertion. -/
theorem norm_siteResolventCoefficient_le {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (k : UpperIndex n) {B : ℝ} (hB : 0 ≤ B) (hG : ∀ i j, ‖G i j‖ ≤ B)
    (m : ℕ) (i j : Fin n) :
    ‖((G * siteMatrix k)^m * G) i j‖ ≤ (2*B)^m * B := by
  simpa using norm_sitePower_apply_le G G k (-1) hB hB hG hG m i j

/-- `l:final1`: an exact finite single-site series carries a uniform remainder
bound over all matrix entries, including the diagonal-update case. -/
theorem resolventEntry_addAtSite_expansion_error {n : ℕ} (x : UpperEntries n) (k : UpperIndex n)
    (h E η B : ℝ) (hη : η ≠ 0) (hB : 0 ≤ B)
    (hsmall : 2 * |h| * B ≤ 1/2) (hG : ∀ i j, ‖resolventEntry x i j E η‖ ≤ B)
    (m : ℕ) (i j : Fin n) :
    let G := resolventMatrix x E η
    let U := (-(h : ℂ)) • (G * siteMatrix k)
    ‖resolventEntry (addAtSite x k h) i j E η -
      (∑ l ∈ Finset.range m, U^l * G) i j‖ ≤ (2*|h| * B)^m * (2*B) := by
  intro G U
  let R := resolventMatrix (addAtSite x k h) E η
  have hR : ∀ i j, ‖R i j‖ ≤ 2*B :=
    (resolventEntry_addAtSite_bounds x k h E η B hη hB hsmall hG).1
  have hc := norm_sitePower_apply_le G R k h hB (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)
    hG hR m i j
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j)
    (resolventMatrix_addAtSite_expand x k h E η hη m)
  change R i j = ((∑ l ∈ Finset.range m, U^l * G) + U^m * R) i j at h
  change ‖R i j - (∑ l ∈ Finset.range m, U^l * G) i j‖ ≤ _
  rw [h, Matrix.add_apply, add_sub_cancel_left]
  exact hc

end LevyProbe
