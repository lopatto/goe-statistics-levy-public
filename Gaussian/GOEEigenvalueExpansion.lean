module

public import Gaussian.GOERigidityAdapter

/-! Local perturbation at a simple real symmetric spectrum. -/

@[expose] public section

noncomputable section

open Filter Matrix Polynomial Set
open scoped BigOperators Topology Matrix

namespace LevyProbe

private def omittedEigenvalueFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (eig : Fin n → ℝ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  if j = i then 1 else A - eig j • 1

private def omittedEigenvalueProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (eig : Fin n → ℝ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  (List.ofFn (omittedEigenvalueFactor A eig i)).prod

private theorem omittedEigenvalueProduct_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (eig : Fin n → ℝ) (i : Fin n) :
    omittedEigenvalueProduct A eig i = aeval A (∏ j ∈ Finset.univ.erase i, (X - C (eig j))) := by
  classical
  have hP : (∏ j ∈ Finset.univ.erase i, (X - C (eig j))) =
      (List.ofFn (fun j : Fin n => if j = i then 1 else X - C (eig j))).prod := by
    rw [List.prod_ofFn, show Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) by ext; simp,
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : j = i <;> simp [h]
  rw [hP, map_list_prod, List.map_ofFn]
  unfold omittedEigenvalueProduct
  congr 1
  congr 1
  funext j
  unfold omittedEigenvalueFactor
  by_cases h : j = i
  · simp [h]
  · simp [h, Algebra.algebraMap_eq_smul_one]

private theorem mul_omittedEigenvalueProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {eig : Fin n → ℝ} (heig : A.charpoly = ∏ j, (X - C (eig j))) (i : Fin n) :
    A * omittedEigenvalueProduct A eig i = eig i • omittedEigenvalueProduct A eig i := by
  have hp : (X - C (eig i)) * (∏ j ∈ Finset.univ.erase i, (X - C (eig j))) = A.charpoly := by
    rw [heig, mul_comm]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have h := congrArg (aeval A) hp
  simp only [map_mul, map_sub, aeval_X, aeval_C, aeval_self_charpoly] at h
  rw [← omittedEigenvalueProduct_aeval, Algebra.algebraMap_eq_smul_one, sub_mul,
    smul_mul_assoc, one_mul, sub_eq_zero] at h
  exact h

private theorem continuous_omittedEigenvalueProduct {n : ℕ} {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin n) (Fin n) ℝ} {eig : X → Fin n → ℝ} (hA : Continuous A) (heig : Continuous eig) (i : Fin n) :
    Continuous (fun t => omittedEigenvalueProduct (A t) (eig t) i) := by
  have hFactor (j : Fin n) : Continuous (fun t => omittedEigenvalueFactor (A t) (eig t) i j) := by
    unfold omittedEigenvalueFactor
    split_ifs
    · exact continuous_const
    · exact hA.sub (((continuous_apply j).comp heig).smul continuous_const)
  have hProd (L : List (Fin n)) : Continuous (fun t =>
      (L.map (omittedEigenvalueFactor (A t) (eig t) i)).prod) := by
    induction L with
    | nil => exact continuous_const
    | cons j L ih => exact (hFactor j).matrix_mul ih
  simpa only [omittedEigenvalueProduct, List.map_ofFn, Function.comp_id] using
    hProd (List.ofFn (id : Fin n → Fin n))

private theorem omittedEigenvalueProduct_diagonal {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    omittedEigenvalueProduct (Matrix.diagonal d) d i =
      Matrix.diagonal (fun j => ∏ k ∈ Finset.univ.erase i, (d j - d k)) := by
  let L := List.ofFn (fun k : Fin n => if k = i then (1 : Fin n → ℝ) else fun j => d j - d k)
  have hL : L.prod = (fun j => ∏ k ∈ Finset.univ.erase i, (d j - d k)) := by
    funext j
    rw [show L.prod j = (L.map fun f => f j).prod from map_list_prod (Pi.evalMonoidHom _ j) L,
      show L.map (fun f => f j) = List.ofFn (fun k : Fin n => if k = i then 1 else d j - d k) by
        unfold L
        rw [List.map_ofFn]
        congr 1
        funext k
        by_cases h : k = i <;> simp [h],
      List.prod_ofFn, show Finset.univ.erase i = Finset.univ.filter (fun k => k ≠ i) by ext; simp,
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h : k = i <;> simp [h]
  rw [← hL]
  have h := map_list_prod (Matrix.diagonalRingHom (Fin n) ℝ) L
  unfold L at h
  rw [List.map_ofFn] at h
  change omittedEigenvalueProduct (Matrix.diagonal d) d i =
    Matrix.diagonal L.prod
  rw [show Matrix.diagonal L.prod = _ from h]
  unfold omittedEigenvalueProduct
  congr 1
  congr 1
  funext k
  change omittedEigenvalueFactor (Matrix.diagonal d) d i k =
    Matrix.diagonal (if k = i then (1 : Fin n → ℝ) else fun j => d j - d k)
  unfold omittedEigenvalueFactor
  by_cases hki : k = i
  · rw [ite_eq_left hki, ite_eq_left hki]
    exact Matrix.diagonal_one.symm
  · rw [ite_eq_right hki, ite_eq_right hki]
    ext j l
    by_cases hj : j = l <;> simp [hj]

private def perturbedEigenvector {n : ℕ}
    (p : (Fin n → ℝ) × UpperEntries n) (i : Fin n) : Fin n → ℝ :=
  let x := diagonalEntries p.1 + p.2
  omittedEigenvalueProduct (symmetricFill x) (ascendingGOEEigenvalue x) i *ᵥ Pi.single i 1

private theorem continuous_diagonalPlusUpper (n : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × UpperEntries n => diagonalEntries p.1 + p.2) := by
  have hDiag : Continuous (diagonalEntries : (Fin n → ℝ) → UpperEntries n) := by
    apply continuous_pi
    intro q
    unfold diagonalEntries
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  exact (hDiag.comp continuous_fst).add continuous_snd

private theorem continuous_perturbedEigenvector {n : ℕ} (i : Fin n) :
    Continuous (fun p : (Fin n → ℝ) × UpperEntries n => perturbedEigenvector p i) := by
  have hStart := continuous_diagonalPlusUpper n
  have hM : Continuous (symmetricFill : UpperEntries n → Matrix (Fin n) (Fin n) ℝ) :=
    continuous_matrix fun j k => continuous_apply (⟨(min j k, max j k), min_le_max⟩ : UpperIndex n)
  exact (continuous_omittedEigenvalueProduct (hM.comp hStart)
    ((continuous_ascendingGOEEigenvalues n).comp hStart) i).matrix_mulVec continuous_const

private theorem perturbedEigenvector_zero {n : ℕ} {d : Fin n → ℝ} (hd : Monotone d) (i : Fin n) :
    perturbedEigenvector (d, 0) i =
      (∏ j ∈ Finset.univ.erase i, (d i - d j)) • Pi.single i 1 := by
  unfold perturbedEigenvector
  dsimp only
  rw [add_zero, symmetricFill_diagonalEntries, ascendingGOEEigenvalue_diagonalEntries hd,
    omittedEigenvalueProduct_diagonal, Matrix.diagonal_mulVec_single, mul_one, ← Pi.single_smul,
    smul_eq_mul, mul_one]

private theorem perturbedEigenvector_eigenpair {n : ℕ}
    (p : (Fin n → ℝ) × UpperEntries n) (i : Fin n) :
    (Matrix.diagonal p.1 + symmetricFill p.2) *ᵥ perturbedEigenvector p i =
      ascendingGOEEigenvalue (diagonalEntries p.1 + p.2) i • perturbedEigenvector p i := by
  let x := diagonalEntries p.1 + p.2
  have hA : symmetricFill x = Matrix.diagonal p.1 + symmetricFill p.2 := by
    rw [← symmetricFill_diagonalEntries p.1]
    rfl
  have h := mul_omittedEigenvalueProduct (symmetricFill x) (charpoly_symmetricFill_ascending x) i
  unfold perturbedEigenvector
  dsimp only
  rw [← hA, Matrix.mulVec_mulVec]
  exact congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A *ᵥ Pi.single i 1) h |>.trans
    (Matrix.smul_mulVec _ _ _)

private def diagonalPerturbation {n : ℕ} (d : Fin n → ℝ) (w : UpperEntries n) (t : ℝ) : UpperEntries n :=
  diagonalEntries d + t • w

private theorem exists_continuous_eigenvector_diagonalPerturbation {n : ℕ} {d : Fin n → ℝ}
    (hd : StrictMono d) (w : UpperEntries n) (i : Fin n) :
    ∃ v : ℝ → Fin n → ℝ, Continuous v ∧ v 0 i ≠ 0 ∧
      (∀ j ≠ i, v 0 j = 0) ∧
      ∀ t, (Matrix.diagonal d + t • symmetricFill w) *ᵥ v t =
        ascendingGOEEigenvalue (diagonalPerturbation d w t) i • v t := by
  let v (t : ℝ) := perturbedEigenvector (d, t • w) i
  have hv : Continuous v :=
    (continuous_perturbedEigenvector i).comp (continuous_const.prodMk (continuous_id.smul continuous_const))
  have hAtZero : v 0 = (∏ j ∈ Finset.univ.erase i, (d i - d j)) • Pi.single i 1 := by
    unfold v
    rw [zero_smul, perturbedEigenvector_zero hd.monotone]
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · rw [hAtZero, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj).symm (hd.injective h))
  · intro j hj
    rw [hAtZero, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
  · intro t
    exact perturbedEigenvector_eigenpair (d, t • w) i

/-- At a simple ordered diagonal, the eigenvalue has the usual first-order directional
derivative and the exact second-order reciprocal-gap coefficient. -/
theorem ascendingGOEEigenvalue_perturbation_at_diagonal {n : ℕ} {d : Fin n → ℝ}
    (hd : StrictMono d) (w : UpperEntries n) (i : Fin n) :
    let f (t : ℝ) := ascendingGOEEigenvalue (diagonalEntries d + t • w) i
    HasDerivAt f (symmetricFill w i i) 0 ∧
      Tendsto (fun t => (f t - d i - t * symmetricFill w i i) / t^2) (𝓝[≠] (0 : ℝ))
        (𝓝 (∑ j ∈ Finset.univ.erase i, (symmetricFill w i j)^2 / (d i - d j))) := by
  let eig (t : ℝ) := ascendingGOEEigenvalue (diagonalPerturbation d w t) i
  let W := symmetricFill w
  obtain ⟨v, hv, hv₀, hZero, hEig⟩ := exists_continuous_eigenvector_diagonalPerturbation hd w i
  let R (j : Fin n) (t : ℝ) := ∑ k, W j k * v t k
  let S (t : ℝ) := ∑ j ∈ Finset.univ.erase i, W i j * R j t / (eig t - d j)
  have heig : Continuous eig := (continuous_apply i).comp ((continuous_ascendingGOEEigenvalues n).comp (by
    unfold diagonalPerturbation
    fun_prop))
  have heig₀ : eig 0 = d i := by
    unfold eig diagonalPerturbation
    rw [zero_smul, add_zero, ascendingGOEEigenvalue_diagonalEntries hd.monotone]
  have hCoord (t : ℝ) (j : Fin n) : d j * v t j + t * R j t = eig t * v t j := by
    have h := congrFun (hEig t) j
    rw [Matrix.add_mulVec, Matrix.smul_mulVec] at h
    change (Matrix.diagonal d *ᵥ v t) j + t * (W *ᵥ v t) j = eig t * v t j at h
    rw [Matrix.mulVec_diagonal] at h
    exact h
  have hR (j : Fin n) : Continuous (R j) := by
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul ((continuous_apply k).comp hv)
  have hR₀ (j : Fin n) : R j 0 = W j i * v 0 i := by
    exact Finset.sum_eq_single i (fun k _ hk => by rw [hZero k hk, mul_zero]) (by simp)
  have hvI : Continuous (fun t => v t i) := (continuous_apply i).comp hv
  have hvNear : ∀ᶠ t in 𝓝 (0 : ℝ), v t i ≠ 0 := hvI.continuousAt.eventually_ne hv₀
  have hGap₀ (j : Fin n) (hj : j ∈ Finset.univ.erase i) : eig 0 - d j ≠ 0 := by
    rw [heig₀]
    exact sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj).symm (hd.injective h))
  have hGapNear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j ∈ Finset.univ.erase i, eig t - d j ≠ 0 := by
    refine (Finset.univ.erase i).eventually_all.2 fun j hj => ?_
    exact (heig.sub continuous_const).continuousAt.eventually_ne (hGap₀ j hj)
  have hPunct : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := by
    filter_upwards [show ({0} : Set ℝ)ᶜ ∈ 𝓝[≠] (0 : ℝ) from self_mem_nhdsWithin] with t ht
    exact ht
  change HasDerivAt eig (W i i) 0 ∧ Tendsto (fun t => (eig t - d i - t * W i i) / t^2)
    (𝓝[≠] (0 : ℝ)) (𝓝 (∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j)))
  constructor
  · apply hasDerivAt_iff_tendsto_slope_zero.2
    have hc := (hR i).continuousAt.div hvI.continuousAt hv₀
    have hVal : R i 0 / v 0 i = W i i := by
      rw [hR₀]
      field_simp
    have hL : Tendsto (fun t => R i t / v t i) (𝓝[≠] (0 : ℝ)) (𝓝 (W i i)) :=
      hVal ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
    apply hL.congr'
    filter_upwards [hvNear.filter_mono nhdsWithin_le_nhds, hPunct] with t ht ht₀
    simp only [zero_add, heig₀, smul_eq_mul]
    rw [← div_eq_inv_mul]
    symm
    apply (div_eq_div_iff ht₀ ht).2
    nlinarith [hCoord t i]
  · have hS : ContinuousAt S 0 := by
      simpa only [S, ContinuousAt, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
        using tendsto_finsetSum (Finset.univ.erase i)
        (fun j hj => ((continuousAt_const.mul (hR j).continuousAt).div
          (heig.sub continuous_const).continuousAt (hGap₀ j hj)).tendsto)
    have hVal : S 0 / v 0 i = ∑ j ∈ Finset.univ.erase i, W i j^2 / (d i - d j) := by
      unfold S
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hSym : W j i = W i j := by simp [W, symmetricFill, min_comm, max_comm]
      have hgap : d i - d j ≠ 0 := heig₀ ▸ hGap₀ j hj
      rw [hR₀, heig₀, hSym]
      field_simp
    have hL : Tendsto (fun t => S t / v t i) (𝓝[≠] (0 : ℝ))
        (𝓝 (∑ j ∈ Finset.univ.erase i, W i j^2 / (d i - d j))) :=
      hVal ▸ (hS.div hvI.continuousAt hv₀).tendsto.mono_left nhdsWithin_le_nhds
    apply hL.congr'
    filter_upwards [hvNear.filter_mono nhdsWithin_le_nhds, hGapNear.filter_mono nhdsWithin_le_nhds, hPunct]
      with t hv' hgap ht
    have hvj (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
        v t j = t * R j t / (eig t - d j) := by
      apply (eq_div_iff (hgap j hj)).2
      nlinarith [hCoord t j]
    have hSum : (∑ j ∈ Finset.univ.erase i, W i j * v t j) = t * S t := by
      unfold S
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hvj j hj]
      ring
    have hSplit : R i t = W i i * v t i + t * S t := by
      unfold R
      rw [← hSum, add_comm]
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    have hCoeff := hCoord t i
    rw [hSplit] at hCoeff
    symm
    apply (div_eq_div_iff (pow_ne_zero 2 ht) hv').2
    nlinarith


/-- Orthogonal diagonalization transports the directional expansion to any simple real matrix. -/
theorem ascendingGOEEigenvalue_perturbation {n : ℕ} {x : UpperEntries n}
    (hx : StrictMono (ascendingGOEEigenvalue x)) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (hU : orthogonalConjugation U (diagonalEntries (ascendingGOEEigenvalue x)) = x)
    (w : UpperEntries n) (i : Fin n) :
    let d := ascendingGOEEigenvalue x
    let W := symmetricFill ((orthogonalConjugation U).symm w)
    let f (t : ℝ) := ascendingGOEEigenvalue (x + t • w) i
    HasDerivAt f (W i i) 0 ∧
      Tendsto (fun t => (f t - d i - t * W i i) / t^2) (𝓝[≠] (0 : ℝ))
        (𝓝 (∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j))) := by
  let d := ascendingGOEEigenvalue x
  let w' := (orthogonalConjugation U).symm w
  have he (t : ℝ) : orthogonalConjugation U (diagonalEntries d + t • w') = x + t • w := by
    rw [map_add, map_smul, hU, ContinuousLinearEquiv.apply_symm_apply]
  have heig : (fun t : ℝ => ascendingGOEEigenvalue (x + t • w) i) =
      fun t => ascendingGOEEigenvalue (diagonalEntries d + t • w') i := by
    funext t
    rw [← he t, ascendingGOEEigenvalue_orthogonalConjugation]
  have ht (t : ℝ) : ascendingGOEEigenvalue (x + t • w) i =
      ascendingGOEEigenvalue (diagonalEntries d + t • w') i := congrFun heig t
  dsimp only
  rw [heig]
  simp_rw [ht]
  exact ascendingGOEEigenvalue_perturbation_at_diagonal hx w' i

private def perturbedEigenvalue {n : ℕ} (p : (Fin n → ℝ) × UpperEntries n) (i : Fin n) : ℝ :=
  ascendingGOEEigenvalue (diagonalEntries p.1 + p.2) i

private theorem continuous_perturbedEigenvalue {n : ℕ} (i : Fin n) :
    Continuous (fun p : (Fin n → ℝ) × UpperEntries n => perturbedEigenvalue p i) :=
  (continuous_apply i).comp ((continuous_ascendingGOEEigenvalues n).comp (continuous_diagonalPlusUpper n))

private def eigenvalueExpansionFactor {n : ℕ} (p : (Fin n → ℝ) × UpperEntries n) (i j k : Fin n) : ℝ :=
  perturbedEigenvector p i k / ((perturbedEigenvalue p i - p.1 j) * perturbedEigenvector p i i)

private theorem perturbedEigenvalue_zero {n : ℕ} {d : Fin n → ℝ} (hd : Monotone d) (i : Fin n) :
    perturbedEigenvalue (d, 0) i = d i := by
  simp only [perturbedEigenvalue, add_zero, ascendingGOEEigenvalue_diagonalEntries hd]

private theorem perturbedEigenvector_zero_ne {n : ℕ} {d : Fin n → ℝ} (hd : StrictMono d) (i : Fin n) :
    perturbedEigenvector (d, 0) i i ≠ 0 := by
  rw [perturbedEigenvector_zero hd.monotone, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  exact Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj).symm (hd.injective h))

private theorem eigenvalueExpansionFactor_zero {n : ℕ} {d : Fin n → ℝ} (hd : StrictMono d)
    (i j k : Fin n) :
    eigenvalueExpansionFactor (d, 0) i j k = if k = i then (d i - d j)⁻¹ else 0 := by
  unfold eigenvalueExpansionFactor
  rw [perturbedEigenvalue_zero hd.monotone]
  by_cases hk : k = i
  · rw [hk, ite_eq_left rfl]
    change perturbedEigenvector (d, 0) i i / ((d i - d j) * perturbedEigenvector (d, 0) i i) = _
    rw [mul_comm (d i - d j), div_mul_eq_div_div, div_self (perturbedEigenvector_zero_ne hd i), one_div]
  · rw [ite_eq_right hk, perturbedEigenvector_zero hd.monotone, Pi.smul_apply, Pi.single_eq_of_ne hk,
      smul_zero, zero_div]

private theorem eigenvalueExpansion_eq_sum {n : ℕ} (p : (Fin n → ℝ) × UpperEntries n) (i : Fin n)
    (hV : perturbedEigenvector p i i ≠ 0)
    (hG : ∀ j ∈ Finset.univ.erase i, perturbedEigenvalue p i - p.1 j ≠ 0) :
    perturbedEigenvalue p i - p.1 i - symmetricFill p.2 i i =
      ∑ j ∈ Finset.univ.erase i, ∑ k, symmetricFill p.2 i j * symmetricFill p.2 j k *
        eigenvalueExpansionFactor p i j k := by
  let d := p.1
  let W := symmetricFill p.2
  let v := perturbedEigenvector p i
  let e := perturbedEigenvalue p i
  let R (j : Fin n) : ℝ := ∑ k, W j k * v k
  have hCoord (j : Fin n) : d j * v j + R j = e * v j := by
    have h := congrFun (perturbedEigenvector_eigenpair p i) j
    rw [Matrix.add_mulVec] at h
    change (Matrix.diagonal d *ᵥ v) j + (W *ᵥ v) j = e * v j at h
    rw [Matrix.mulVec_diagonal] at h
    exact h
  have hSplit : R i = (∑ j ∈ Finset.univ.erase i, W i j * v j) + W i i * v i :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hVj (j : Fin n) (hj : j ∈ Finset.univ.erase i) : v j = R j / (e - d j) := by
    apply (eq_div_iff (hG j hj)).2
    nlinarith [hCoord j]
  calc
    _ = (∑ j ∈ Finset.univ.erase i, W i j * v j) / v i := by
      apply (eq_div_iff hV).2
      have h := hCoord i
      rw [hSplit] at h
      change (e - d i - W i i) * v i = _
      nlinarith
    _ = _ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hVj j hj]
      unfold R
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      change _ = W i j * W j k * (v k / ((e - d j) * v i))
      field_simp [hG j hj, hV]

private theorem eigenvalueExpansion_base_sum {n : ℕ} {d : Fin n → ℝ} (hd : StrictMono d)
    (w : UpperEntries n) (i : Fin n) :
    (∑ j ∈ Finset.univ.erase i, (symmetricFill w i j)^2 / (d i - d j)) =
      ∑ j ∈ Finset.univ.erase i, ∑ k, symmetricFill w i j * symmetricFill w j k *
        eigenvalueExpansionFactor (d, 0) i j k := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [eigenvalueExpansionFactor_zero hd]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
    have hSym : symmetricFill w j i = symmetricFill w i j := by simp [symmetricFill, min_comm, max_comm]
    rw [hSym, pow_two, div_eq_mul_inv]
  · intro k _ hk
    simp [hk]
  · simp

private theorem eigenvalueExpansionFactor_controls_near_zero {n : ℕ} {d : Fin n → ℝ}
    (hd : StrictMono d) (i : Fin n) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ p : (Fin n → ℝ) × UpperEntries n in 𝓝 (d, 0),
      perturbedEigenvector p i i ≠ 0 ∧ (∀ j ∈ Finset.univ.erase i, perturbedEigenvalue p i - p.1 j ≠ 0) ∧
        ∀ j ∈ Finset.univ.erase i, ∀ k,
          |eigenvalueExpansionFactor p i j k - eigenvalueExpansionFactor (p.1, 0) i j k| < c := by
  let p₀ : (Fin n → ℝ) × UpperEntries n := (d, 0)
  have hV (k : Fin n) : Continuous (fun p : (Fin n → ℝ) × UpperEntries n => perturbedEigenvector p i k) :=
    (continuous_apply k).comp (continuous_perturbedEigenvector i)
  have hG (j : Fin n) :
      Continuous (fun p : (Fin n → ℝ) × UpperEntries n => perturbedEigenvalue p i - p.1 j) :=
    (continuous_perturbedEigenvalue i).sub ((continuous_apply j).comp continuous_fst)
  have hG₀ (j : Fin n) (hj : j ∈ Finset.univ.erase i) : perturbedEigenvalue p₀ i - p₀.1 j ≠ 0 := by
    change perturbedEigenvalue (d, 0) i - d j ≠ 0
    rw [perturbedEigenvalue_zero hd.monotone]
    exact sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj).symm (hd.injective h))
  have hv := (hV i).continuousAt.eventually_ne (perturbedEigenvector_zero_ne hd i)
  have hg : ∀ᶠ p in 𝓝 p₀, ∀ j ∈ Finset.univ.erase i, perturbedEigenvalue p i - p.1 j ≠ 0 :=
    (Finset.univ.erase i).eventually_all.2 fun j hj => (hG j).continuousAt.eventually_ne (hG₀ j hj)
  have hSmall : ∀ᶠ p in 𝓝 p₀, ∀ j ∈ Finset.univ.erase i, ∀ k,
      |eigenvalueExpansionFactor p i j k - eigenvalueExpansionFactor (p.1, 0) i j k| < c := by
    refine (Finset.univ.erase i).eventually_all.2 fun j hj => Filter.eventually_all.2 fun k => ?_
    have hA : ContinuousAt (fun p => eigenvalueExpansionFactor p i j k) p₀ :=
      (hV k).continuousAt.div ((hG j).mul (hV i)).continuousAt
        (mul_ne_zero (hG₀ j hj) (perturbedEigenvector_zero_ne hd i))
    let f (p : (Fin n → ℝ) × UpperEntries n) := (p.1, (0 : UpperEntries n))
    have hf : Continuous f := continuous_fst.prodMk continuous_const
    have hB : ContinuousAt (fun p : (Fin n → ℝ) × UpperEntries n =>
        eigenvalueExpansionFactor (p.1, 0) i j k) p₀ := by
      change ContinuousAt ((fun p => eigenvalueExpansionFactor p i j k) ∘ f) p₀
      exact hA.comp_of_eq hf.continuousAt (show f p₀ = p₀ from rfl)
    have hLim : Tendsto (fun p : (Fin n → ℝ) × UpperEntries n =>
        |eigenvalueExpansionFactor p i j k - eigenvalueExpansionFactor (p.1, 0) i j k|)
        (𝓝 p₀) (𝓝 (0 : ℝ)) := by
      simpa [Real.norm_eq_abs, p₀] using (hA.sub hB).norm.tendsto
    exact hLim.eventually (eventually_lt_nhds hc)
  exact hv.and (hg.and hSmall)

/-- The second-order remainder is uniformly little-oh of the squared perturbation norm
over any compact family of simple ordered diagonal data. -/
theorem ascendingGOEEigenvalue_perturbation_uniform {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hSimple : ∀ d ∈ K, StrictMono d) (i : Fin n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d ∈ K, ∀ w : UpperEntries n, ‖w‖ < δ →
      |ascendingGOEEigenvalue (diagonalEntries d + w) i - d i - symmetricFill w i i -
          (∑ j ∈ Finset.univ.erase i, (symmetricFill w i j)^2 / (d i - d j))| ≤ ε * ‖w‖^2 := by
  let c : ℝ := ε / ((n : ℝ) + 1)^2
  have hc : 0 < c := by unfold c; positivity
  let G : Set ((Fin n → ℝ) × UpperEntries n) := {p |
    perturbedEigenvector p i i ≠ 0 ∧ (∀ j ∈ Finset.univ.erase i, perturbedEigenvalue p i - p.1 j ≠ 0) ∧
      ∀ j ∈ Finset.univ.erase i, ∀ k,
        |eigenvalueExpansionFactor p i j k - eigenvalueExpansionFactor (p.1, 0) i j k| < c}
  have hNeigh : K ×ˢ ({0} : Set (UpperEntries n)) ⊆ interior G := by
    rintro ⟨d, w⟩ ⟨hd, hw⟩
    obtain rfl : w = 0 := hw
    exact mem_interior_iff_mem_nhds.2 (eigenvalueExpansionFactor_controls_near_zero (hSimple d hd) i hc)
  obtain ⟨U, V, _, hV, hU, h0, hUV⟩ := generalized_tube_lemma hK isCompact_singleton isOpen_interior hNeigh
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0 (Set.mem_singleton 0)))
  refine ⟨δ, hδ, ?_⟩
  intro d hd w hw
  let p : (Fin n → ℝ) × UpperEntries n := (d, w)
  have hp : p ∈ G := interior_subset (hUV ⟨hU hd, hBall (mem_ball_zero_iff.mpr hw)⟩)
  obtain ⟨hv, hg, hS⟩ := hp
  let W := symmetricFill w
  let E (j k : Fin n) := W i j * W j k *
    (eigenvalueExpansionFactor p i j k - eigenvalueExpansionFactor (d, 0) i j k)
  have hExact : perturbedEigenvalue p i - d i - W i i -
      (∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j)) =
        ∑ j ∈ Finset.univ.erase i, ∑ k, E j k := by
    have hFirst := eigenvalueExpansion_eq_sum p i hv hg
    change perturbedEigenvalue p i - d i - W i i = _ at hFirst
    rw [hFirst, eigenvalueExpansion_base_sum (hSimple d hd) w i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [E, p, W]
    ring
  change |perturbedEigenvalue p i - d i - W i i -
    (∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j))| ≤ _
  rw [hExact, ← Real.norm_eq_abs]
  have hW (j k : Fin n) : |W j k| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm w (⟨(min j k, max j k), min_le_max⟩ : UpperIndex n)
  have hTerm (j : Fin n) (hj : j ∈ Finset.univ.erase i) (k : Fin n) : ‖E j k‖ ≤ ‖w‖^2*c := by
    unfold E
    rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_two]
    exact mul_le_mul
      (mul_le_mul (hW i j) (hW j k) (abs_nonneg _) (norm_nonneg _))
      (hS j hj k).le (abs_nonneg _) (by positivity)
  have hCount : ((Finset.univ.erase i).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_erase_le.trans (le_of_eq (Fintype.card_fin n)))
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖∑ k, E j k‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ k : Fin n, ‖w‖^2*c :=
      Finset.sum_le_sum (fun j hj => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hTerm j hj k))
    _ = ((Finset.univ.erase i).card : ℝ) * ((n : ℝ) * (‖w‖^2*c)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1)^2 * c * ‖w‖^2 := by
      calc
        _ ≤ (n : ℝ) * ((n : ℝ) * (‖w‖^2*c)) := mul_le_mul_of_nonneg_right hCount (by positivity)
        _ = (n : ℝ)^2 * c * ‖w‖^2 := by ring
        _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right zero_le_one
    _ = _ := by
      unfold c
      field_simp

/-- The polynomial spectral projection to one ascending rank. Its stated projection properties
apply where that rank is simple. -/
def ascendingGOESpectralProjector {n : ℕ} (x : UpperEntries n) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let d := ascendingGOEEigenvalue x
  (∏ j ∈ Finset.univ.erase i, (d i-d j))⁻¹ •
    aeval (symmetricFill x) (∏ j ∈ Finset.univ.erase i, (X - C (d j)))

private theorem spectralProjector_eq_omittedProduct {n : ℕ} (x : UpperEntries n) (i : Fin n) :
    ascendingGOESpectralProjector x i =
      (∏ j ∈ Finset.univ.erase i, (ascendingGOEEigenvalue x i - ascendingGOEEigenvalue x j))⁻¹ •
        omittedEigenvalueProduct (symmetricFill x) (ascendingGOEEigenvalue x) i := by
  rw [ascendingGOESpectralProjector, omittedEigenvalueProduct_aeval]

/-- The rank projection varies continuously on the simple-spectrum region. -/
theorem continuousOn_ascendingGOESpectralProjector {n : ℕ} (i : Fin n) :
    ContinuousOn (fun x : UpperEntries n => ascendingGOESpectralProjector x i)
      {x | StrictMono (ascendingGOEEigenvalue x)} := by
  let d := (ascendingGOEEigenvalue : UpperEntries n → Fin n → ℝ)
  have hd (j : Fin n) : Continuous (fun x => d x j) := (continuous_apply j).comp (continuous_ascendingGOEEigenvalues n)
  have hG : Continuous (fun x => ∏ j ∈ Finset.univ.erase i, (d x i - d x j)) :=
    continuous_finsetProd _ fun j _ => (hd i).sub (hd j)
  have hA : Continuous (symmetricFill : UpperEntries n → Matrix (Fin n) (Fin n) ℝ) :=
    continuous_matrix fun j k => continuous_apply (⟨(min j k, max j k), min_le_max⟩ : UpperIndex n)
  have hP := continuous_omittedEigenvalueProduct hA (continuous_ascendingGOEEigenvalues n) i
  let S : Set (UpperEntries n) := {x | StrictMono (ascendingGOEEigenvalue x)}
  have hN (x : UpperEntries n) (hx : x ∈ S) : (∏ j ∈ Finset.univ.erase i, (d x i - d x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj).symm ((show StrictMono (d x) from hx).injective h))
  simp_rw [spectralProjector_eq_omittedProduct]
  exact (hG.continuousOn.inv₀ hN).smul hP.continuousOn

private theorem omittedEigenvalueProduct_map_conj {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (i : Fin n) :
    omittedEigenvalueProduct (Unitary.conjStarAlgAut ℝ _ U A) d i =
      Unitary.conjStarAlgAut ℝ _ U (omittedEigenvalueProduct A d i) := by
  unfold omittedEigenvalueProduct
  rw [map_list_prod, List.map_ofFn]
  congr 1
  congr 1
  funext j
  change omittedEigenvalueFactor (Unitary.conjStarAlgAut ℝ _ U A) d i j =
    Unitary.conjStarAlgAut ℝ _ U (omittedEigenvalueFactor A d i j)
  unfold omittedEigenvalueFactor
  by_cases hj : j = i
  · simp only [hj, ite_true, map_one]
  · simp only [hj, ite_false, map_sub, map_smul, map_one]

private theorem omittedEigenvalueProduct_diagonal_rank {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    omittedEigenvalueProduct (Matrix.diagonal d) d i =
      (∏ j ∈ Finset.univ.erase i, (d i-d j)) • Matrix.diagonal (Pi.single i 1) := by
  rw [omittedEigenvalueProduct_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst k
    rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · rw [Pi.smul_apply, Pi.single_eq_of_ne hki, smul_zero]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩) (sub_self _)

/-- In every ordered orthogonal eigenframe, the polynomial rank projection is conjugate
to the corresponding single-coordinate projection. -/
theorem ascendingGOESpectralProjector_eq_frame {n : ℕ} {x : UpperEntries n}
    (hx : StrictMono (ascendingGOEEigenvalue x)) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (hU : orthogonalConjugation U (diagonalEntries (ascendingGOEEigenvalue x)) = x) (i : Fin n) :
    ascendingGOESpectralProjector x i = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (Pi.single i 1) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let d := ascendingGOEEigenvalue x
  let c := ∏ j ∈ Finset.univ.erase i, (d i-d j)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hj).symm (hx.injective h))
  have hA : symmetricFill x = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d) := by
    rw [← hU, symmetricFill_orthogonalConjugation, symmetricFill_diagonalEntries]
    simp only [d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [spectralProjector_eq_omittedProduct]
  change c⁻¹ • omittedEigenvalueProduct (symmetricFill x) d i = _
  rw [hA, omittedEigenvalueProduct_map_conj, omittedEigenvalueProduct_diagonal_rank, map_smul]
  change c⁻¹ • (c • Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal (Pi.single i 1))) = _
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

end LevyProbe
