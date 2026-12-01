module

public import CanonicalDefinitions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The eigenvector estimate from the near-microscopic resolvent bound. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The \((i,j)\)-entry of the spectral resolvent of the real symmetric matrix.
The orthonormal eigenvectors in this sum are real. -/
def resolventEntry {n : ℕ} (x : UpperEntries n) (i j : Fin n) (E eta : ℝ) : ℂ :=
  ∑ k, (((symmetricFill_isHermitian x).eigenvectorBasis k i *
      (symmetricFill_isHermitian x).eigenvectorBasis k j : ℝ) : ℂ) /
    ((eigenvalue x k : ℂ) - (E : ℂ) - (eta : ℂ) * Complex.I)

/-- The diagonal resolvent used in §3, `estimategijrijtij`. -/
def diagonalResolvent {n : ℕ} (x : UpperEntries n) (i : Fin n) (E eta : ℝ) : ℂ :=
  resolventEntry x i i E eta

/-- `HStatistics`: the shifted complexification of the real symmetric matrix. -/
def shiftedMatrix {n : ℕ} (x : UpperEntries n) (E eta : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix (symmetricFill x) -
    Matrix.diagonal (fun _ => (E : ℂ) + (eta : ℂ) * Complex.I)

/-- `HStatistics`: the spectral sum inverts the shifted matrix at nonzero height. -/
theorem shiftedMatrix_mul_resolvent {n : ℕ} (x : UpperEntries n) (E eta : ℝ)
    (heta : eta ≠ 0) :
    shiftedMatrix x E eta *
      Matrix.of (fun i j => resolventEntry x i j E eta) = 1 := by
  classical
  let hA := symmetricFill_isHermitian x
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    Complex.ofRealHom.mapMatrix
  let U := φ (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let V := φ (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))
  let z := (E : ℂ) + (eta : ℂ) * Complex.I
  let d : Fin n → ℂ := fun k => (eigenvalue x k : ℂ) - z
  have hUV : U * V = 1 := by
    simpa only [U, V, map_mul, map_one, Unitary.coe_star] using
      congrArg φ (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
  have hVU : V * U = 1 := by
    simpa only [U, V, map_mul, map_one, Unitary.coe_star] using
      congrArg φ (Unitary.coe_star_mul_self hA.eigenvectorUnitary)
  have hdiag :
      φ (symmetricFill x) = U * Matrix.diagonal (fun k => (eigenvalue x k : ℂ)) * V := by
    have h := congrArg φ hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, map_mul, map_mul] at h
    have hφ : φ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) =
        Matrix.diagonal (fun k => (eigenvalue x k : ℂ)) := by
      change (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).map Complex.ofReal =
        Matrix.diagonal (fun k => (eigenvalue x k : ℂ))
      rw [Matrix.diagonal_map (Complex.ofReal_zero)]
      rfl
    rw [hφ] at h
    exact h
  have hscalar : U * Matrix.diagonal (fun _ => z) * V = Matrix.diagonal (fun _ => z) := by
    have h : U * Matrix.diagonal (fun _ => z) = z • U := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rw [h, smul_mul_assoc, hUV]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hshift : shiftedMatrix x E eta = U * Matrix.diagonal d * V := by
    change φ (symmetricFill x) - Matrix.diagonal (fun _ => z) = _
    rw [hdiag, ← hscalar]
    have hd : Matrix.diagonal d = Matrix.diagonal (fun k => (eigenvalue x k : ℂ)) -
        Matrix.diagonal (fun _ => z) := (Matrix.diagonal_sub _ _).symm
    rw [hd, mul_sub, sub_mul]
  have hd0 (k : Fin n) : d k ≠ 0 := by
    intro hk
    have him := congrArg Complex.im hk
    have : -eta = 0 := by
      simpa [d, z, Complex.mul_im] using him
    exact heta (neg_eq_zero.mp this)
  have hU (i k : Fin n) : U i k = (hA.eigenvectorBasis k i : ℂ) := by
    simp [U, φ, RingHom.mapMatrix_apply]
  have hV (i k : Fin n) : V k i = (hA.eigenvectorBasis k i : ℂ) := by
    simp [V, φ, RingHom.mapMatrix_apply, Matrix.star_apply]
  have hres :
      Matrix.of (fun i j => resolventEntry x i j E eta) =
        U * Matrix.diagonal (fun k => (d k)⁻¹) * V := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, resolventEntry, Matrix.mul_diagonal, hU, hV]
    apply Finset.sum_congr rfl
    intro k _
    have hden : ((eigenvalue x k : ℂ) - (E : ℂ) - (eta : ℂ) * Complex.I) = d k := by
      simp [d, z, sub_add_eq_sub_sub]
    rw [hden, Complex.ofReal_mul, div_eq_mul_inv]
    ring
  have hprod : Matrix.diagonal d * Matrix.diagonal (fun k => (d k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [hd0, Matrix.diagonal_one]
  rw [hshift, hres]
  calc
    U * Matrix.diagonal d * V * (U * Matrix.diagonal (fun k => (d k)⁻¹) * V) =
        U * (Matrix.diagonal d * (V * U) * Matrix.diagonal (fun k => (d k)⁻¹)) * V := by
      simp only [mul_assoc]
    _ = 1 := by rw [hVU, mul_one, hprod, mul_one, hUV]

/-- `HStatistics`: the spectral sum is the matrix resolvent. In particular it is
independent of the orthonormal basis in each eigenspace. -/
theorem matrixOf_resolventEntry_eq_inv {n : ℕ} (x : UpperEntries n) (E eta : ℝ)
    (heta : eta ≠ 0) :
    Matrix.of (fun i j => resolventEntry x i j E eta) =
      (shiftedMatrix x E eta)⁻¹ :=
  (Matrix.inv_eq_right_inv (shiftedMatrix_mul_resolvent x E eta heta)).symm

/-- `HStatistics`: the resolvent entries are continuous in the upper-triangular data
at each nonzero height. -/
theorem continuous_resolventEntry {n : ℕ} (i j : Fin n) (E eta : ℝ) (heta : eta ≠ 0) :
    Continuous fun x : UpperEntries n => resolventEntry x i j E eta := by
  have hshift : Continuous fun x : UpperEntries n => shiftedMatrix x E eta := by
    unfold shiftedMatrix
    refine Continuous.sub ?_ continuous_const
    apply continuous_matrix
    intro k l
    exact Complex.continuous_ofReal.comp (continuous_apply _)
  have hinv : Continuous fun x : UpperEntries n => (shiftedMatrix x E eta)⁻¹ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hdet : (shiftedMatrix x E eta).det ≠ 0 := by
      intro hz
      have hm := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A.det)
        (shiftedMatrix_mul_resolvent x E eta heta)
      rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at hm
      exact zero_ne_one hm
    have h := continuousAt_inv₀ hdet
    rw [← Ring.inverse_eq_inv'] at h
    exact (continuousAt_matrix_inv _ h).comp'
      (f := fun y : UpperEntries n => shiftedMatrix y E eta) hshift.continuousAt
  have hentry := (continuous_apply j).comp ((continuous_apply i).comp hinv)
  convert hentry using 1
  funext x
  exact congrFun (congrFun (matrixOf_resolventEntry_eq_inv x E eta heta) i) j

/-- `HStatistics`: the imaginary resolvent controls every unit eigenvector, including
individual vectors in a multiple eigenspace. -/
theorem eigenvector_sq_le_im_diagonalResolvent {n : ℕ} (x : UpperEntries n)
    (E eta : ℝ) (heta : 0 < eta) (u : Fin n → ℝ)
    (hu : (symmetricFill x).mulVec u = E • u)
    (hunit : ∑ j, u j ^ 2 = 1) (i : Fin n) :
    u i ^ 2 ≤ eta * (diagonalResolvent x i E eta).im := by
  classical
  let hA := symmetricFill_isHermitian x
  let b := hA.eigenvectorBasis
  let A := (symmetricFill x).toEuclideanLin
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  let c (k : Fin n) : ℝ := b.repr v k
  let s := Finset.univ.filter (fun k => eigenvalue x k = E)
  have hSymm : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hv : A v = E • v := by
    apply WithLp.ofLp_injective 2
    exact hu
  have hb (k : Fin n) : A (b k) = eigenvalue x k • b k := by
    apply WithLp.ofLp_injective 2
    exact hA.mulVec_eigenvectorBasis k
  have hc (k : Fin n) (hk : eigenvalue x k ≠ E) : c k = 0 := by
    have h := hSymm (b k) v
    rw [hb, hv, real_inner_smul_left, real_inner_smul_right] at h
    have hcoef : eigenvalue x k * c k = E * c k := by
      simpa only [c, b.repr_apply_apply] using h
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hk)
    exact sub_mul (eigenvalue x k) E (c k) |>.trans (sub_eq_zero.mpr hcoef)
  have hnorm : ∑ k, c k ^ 2 = 1 := by
    calc
      ∑ k, c k ^ 2 = ‖b.repr v‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      _ = ‖v‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = 1 := (EuclideanSpace.real_norm_sq_eq v).trans hunit
  have hnorms : ∑ k ∈ s, c k ^ 2 = 1 := by
    dsimp only [s]
    rw [← hnorm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : eigenvalue x k = E
    · simp [hk]
    · simp [hk, hc k hk]
  have hsum : ∑ k ∈ s, c k * b k i = u i := by
    have hfull : ∑ k, c k * b k i = u i := by
      have h := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) (b.sum_repr v)
      simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul] using h
    dsimp only [s]
    rw [← hfull, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : eigenvalue x k = E
    · simp [hk]
    · simp [hk, hc k hk]
  have hbessel : u i ^ 2 ≤ ∑ k ∈ s, b k i ^ 2 := by
    simpa only [hsum, hnorms, one_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq s c (fun k => b k i))
  let w (k : Fin n) : ℝ :=
    eta * ((((b k i * b k i : ℝ) : ℂ)) /
      ((eigenvalue x k : ℂ) - (E : ℂ) - (eta : ℂ) * Complex.I)).im
  have hw_form (k : Fin n) :
      w k = (b k i)^2 * eta^2 / ((eigenvalue x k - E)^2 + eta^2) := by
    simp only [w, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, zero_mul, mul_zero, mul_one, add_zero, sub_zero, sub_self,
      zero_sub, zero_div, neg_mul, mul_neg, neg_neg]
    rw [← mul_div_assoc]
    ring
  have hwnonneg (k : Fin n) : 0 ≤ w k := by
    rw [hw_form]
    positivity
  have hweq (k : Fin n) (hk : k ∈ s) : w k = (b k i)^2 := by
    have heq : eigenvalue x k = E := (Finset.mem_filter.mp hk).2
    rw [hw_form, heq, sub_self, zero_pow (by decide), zero_add, mul_div_cancel_right₀]
    positivity
  calc
    u i ^ 2 ≤ ∑ k ∈ s, b k i ^ 2 := hbessel
    _ = ∑ k ∈ s, w k := Finset.sum_congr rfl fun k hk => (hweq k hk).symm
    _ ≤ ∑ k, w k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun k _ _ => hwnonneg k
    _ = eta * (diagonalResolvent x i E eta).im := by
      unfold diagonalResolvent resolventEntry
      simp only [Complex.im_sum, Finset.mul_sum]
      rfl

/-- `gijalpha1201`: some diagonal resolvent in the energy window exceeds the bound
at imaginary height \(N^{\varepsilon-1}\). -/
def diagonalResolventFailure {n : ℕ} (K : Set ℝ) (ε : ℝ) : Set (UpperEntries n) :=
  {x | ∃ E ∈ K, ∃ i : Fin n, Real.rpow n ε <
    ‖diagonalResolvent x i E (Real.rpow n (ε - 1))‖}

/-- `gijalpha1201`: the resolvent failure event is open for any energy set.
An arbitrary union over the energies preserves openness. -/
theorem isOpen_diagonalResolventFailure {n : ℕ} (hn : 0 < n)
    (K : Set ℝ) (ε : ℝ) : IsOpen (@diagonalResolventFailure n K ε) := by
  classical
  have heta : Real.rpow (n : ℝ) (ε - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  have hunion : @diagonalResolventFailure n K ε =
      ⋃ E : K, ⋃ i : Fin n, {x | Real.rpow (n : ℝ) ε <
        ‖diagonalResolvent x i E (Real.rpow n (ε - 1))‖} := by
    ext x
    simp only [diagonalResolventFailure, mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
  rw [hunion]
  refine isOpen_iUnion fun E => isOpen_iUnion fun i => isOpen_lt continuous_const ?_
  exact (continuous_resolventEntry i i E _ heta).norm

/-- `estimategijrijtij`: the consequence for the diagonal at interpolation endpoint \(H\).
Constants and the size threshold may depend on the fixed law, window and exponents. -/
def NearDiagonalBound (laws : ∀ n, Measure (UpperEntries n)) (K : Set ℝ) : Prop :=
  ∀ ε D : ℝ, 0 < ε → ε < 1 → 0 < D → ∃ C : ℝ, 0 < C ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      (laws n (diagonalResolventFailure K ε)).toReal ≤ C * Real.rpow n (-D)

/-- `HStatistics`: eigenvector failure implies near-microscopic diagonal resolvent failure. -/
theorem delocalizationFailure_subset_diagonalResolventFailure {n : ℕ} (hn : 0 < n)
    {K : Set ℝ} {δ ε : ℝ} (hεδ : ε ≤ δ) :
    @delocalizationFailure n K δ ⊆ diagonalResolventFailure K ε := by
  intro x hx
  rcases hx with ⟨E, u, hEK, hEig, hunit, i, hi⟩
  refine ⟨E, hEK, i, ?_⟩
  by_contra! h
  have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have heta : 0 < Real.rpow (n : ℝ) (ε - 1) := Real.rpow_pos_of_pos hnreal _
  have hcoord := eigenvector_sq_le_im_diagonalResolvent x E _ heta u hEig hunit i
  have hk : (diagonalResolvent x i E (Real.rpow n (ε - 1))).im ≤ Real.rpow n ε :=
    (Complex.im_le_norm _).trans h
  apply (not_lt_of_ge ?_) hi
  apply (sq_le_sq₀ (abs_nonneg _) (Real.rpow_nonneg hnreal.le _)).mp
  rw [sq_abs]
  change u i ^ 2 ≤ ((n : ℝ) ^ (δ - 1 / 2)) ^ (2 : ℕ)
  rw [← Real.rpow_mul_natCast hnreal.le]
  calc
    u i ^ 2 ≤ Real.rpow (n : ℝ) (ε - 1) *
        (diagonalResolvent x i E (Real.rpow n (ε - 1))).im := hcoord
    _ ≤ Real.rpow (n : ℝ) (ε - 1) * Real.rpow n ε :=
      mul_le_mul_of_nonneg_left hk heta.le
    _ = Real.rpow (n : ℝ) ((ε - 1) + ε) := (Real.rpow_add hnreal _ _).symm
    _ ≤ Real.rpow (n : ℝ) ((δ - 1 / 2) * (2 : ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

/-- `eigenvectors12`, `eigenvectors02`: the near-microscopic resolvent bound implies
complete delocalization. Finite exceptional sizes are absorbed in the probability constant. -/
theorem delocalized_of_nearDiagonalBound {laws : ∀ n, Measure (UpperEntries n)}
    {K : Set ℝ} (hProb : ∀ n, IsProbabilityMeasure (laws n))
    (hBound : NearDiagonalBound laws K) : Delocalized laws K := by
  intro δ D hδ hD
  let ε := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hε₁ : ε < 1 := (min_le_right δ _).trans_lt (by norm_num)
  obtain ⟨C, hC, N₀, hN₀⟩ := hBound ε D hε hε₁ hD
  let C' := C + Real.rpow (N₀ : ℝ) D + 1
  have hpower : 0 ≤ (N₀ : ℝ) ^ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCC' : C < C' := by dsimp [C']; linarith
  refine ⟨C', hC.trans hCC', ?_⟩
  intro n hn
  let _ : IsProbabilityMeasure (laws n) := hProb n
  have hnreal : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdecay : 0 < Real.rpow (n : ℝ) (-D) := Real.rpow_pos_of_pos hnreal _
  by_cases hlarge : N₀ ≤ n
  · have hsub := delocalizationFailure_subset_diagonalResolventFailure
      (K := K) hn (min_le_left δ (1 / 2))
    calc
      _ ≤ (laws n (diagonalResolventFailure K ε)).toReal :=
        ENNReal.toReal_mono (measure_lt_top _ _).ne (measure_mono hsub)
      _ ≤ C * Real.rpow n (-D) := hN₀ n hlarge hn
      _ < C' * Real.rpow n (-D) := mul_lt_mul_of_pos_right hCC' hdecay
  · have hnN₀ : (n : ℝ) ≤ N₀ := Nat.cast_le.mpr (Nat.le_of_not_ge hlarge)
    have hscale : 1 ≤ Real.rpow (N₀ : ℝ) D * Real.rpow n (-D) := by
      calc
        1 = Real.rpow (n : ℝ) D * Real.rpow n (-D) := by
          change 1 = (n : ℝ) ^ D * (n : ℝ) ^ (-D)
          rw [← Real.rpow_add hnreal, add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnreal.le hnN₀ hD.le) hdecay.le
    calc
      _ ≤ 1 := by
        have hle : laws n (delocalizationFailure K δ) ≤ 1 :=
          (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := laws n))
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle)
      _ ≤ Real.rpow (N₀ : ℝ) D * Real.rpow n (-D) := hscale
      _ < C' * Real.rpow n (-D) := by
        apply mul_lt_mul_of_pos_right _ hdecay
        dsimp [C']
        linarith

end LevyProbe
