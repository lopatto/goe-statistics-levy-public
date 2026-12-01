module

public import Gaussian.MatrixBrownianLaw

/-! Exact Gaussian diagonal increments on deterministic grids of the matrix Brownian motion. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal

namespace LevyProbe

private theorem iIndepFun_of_indepFun_past {ι Ω Y : Type*} [LinearOrder ι]
    [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → Ω → Y}
    (hInd : ∀ i, IndepFun (Z i) (fun ω (j : Iio i) => Z j ω) P) : iIndepFun Z P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hlt ih =>
    intro A hA
    have hi : i ∉ S := fun hm => (lt_irrefl i) (hlt i hm)
    let T : Set (Iio i → Y) := ⋂ j : S, (fun y => y ⟨j.val, hlt j.val j.property⟩) ⁻¹' A j.val
    have hT : MeasurableSet T := MeasurableSet.iInter fun j : S =>
      (hA _ (Finset.mem_insert_of_mem j.property)).preimage (measurable_pi_apply _)
    have hpre : (fun ω (j : Iio i) => Z j ω) ⁻¹' T = ⋂ j ∈ S, Z j ⁻¹' A j := by
      ext ω
      simp only [T, Set.mem_preimage, Set.mem_iInter, Subtype.forall]
    have hins : (⋂ j ∈ insert i S, Z j ⁻¹' A j) = Z i ⁻¹' A i ∩ ⋂ j ∈ S, Z j ⁻¹' A j := by
      ext ω
      simp [Finset.mem_insert]
    rw [hins, ← hpre, (hInd i).measure_inter_preimage_eq_mul _ _ (hA i (Finset.mem_insert_self i S)) hT,
      hpre, ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)), Finset.prod_insert hi]

/-- The matrix path up to a deterministic time, with its coordinate sigma algebra. -/
abbrev MatrixBrownianPast (n : ℕ) (t : ℝ≥0) := Iic t → Matrix (Fin n) (Fin n) ℂ

/-- The diagonal real noise increment in the orthogonal frame selected by the history through
the left endpoint of one deterministic interval. -/
def matrixBrownianRotatedDiagonal {n : ℕ} {Ω : Type*} (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ)
    (H₀ : Matrix (Fin n) (Fin n) ℂ) (s t : ℝ≥0)
    (U : MatrixBrownianPast n s → Matrix.orthogonalGroup (Fin n) ℝ) (ω : Ω) : Fin n → ℝ :=
  let past (u : Iic s) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let inc := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B t ω -
    TauCeti.Probability.matrixBrownian 1 n H₀ B s ω)
  scaledGOEDiagonal 1 (orthogonalConjugation (U past) inc)

private theorem hasLaw_matrixBrownian_past_and_rotatedDiagonal {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    {s t : ℝ≥0} (hst : s ≤ t) {U : MatrixBrownianPast n s → Matrix.orthogonalGroup (Fin n) ℝ} (hU : Measurable U) :
    let past (ω : Ω) (u : Iic s) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
    HasLaw (fun ω => (past ω, matrixBrownianRotatedDiagonal B H₀ s t U ω))
      ((P.map past).prod (Measure.pi fun _ : Fin n => gaussianReal 0
        (⟨2*↑(t-s : ℝ≥0) / (n : ℝ), by positivity⟩ : NNReal))) P := by
  intro past
  have h := hasLaw_matrixBrownian_rotatedDiagonal hB hInd H₀ s (t-s) hU
  have hTime : s + (t-s) = t := add_tsub_cancel_of_le hst
  simpa only [matrixBrownianRotatedDiagonal, hTime] using h

private theorem measurable_matrixBrownian_rotatedDiagonal_from_past {n : ℕ}
    {s t u : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) {U : MatrixBrownianPast n s → Matrix.orthogonalGroup (Fin n) ℝ}
    (hU : Measurable U) :
    let f (p : MatrixBrownianPast n u) :=
      (fun q : Iic s => p ⟨q.val, q.property.trans (hst.trans htu)⟩,
        realUpperEntries (p ⟨t, htu⟩ - p ⟨s, hst.trans htu⟩))
    Measurable (fun p : MatrixBrownianPast n u =>
      scaledGOEDiagonal 1 (orthogonalConjugation (U (f p).1) (f p).2)) := by
  intro f
  have hFst : Measurable (fun p : MatrixBrownianPast n u => (f p).1) :=
    Measurable.of_eval fun q => measurable_pi_apply (⟨q.val, q.property.trans (hst.trans htu)⟩ : Iic u)
  have hSnd : Measurable (fun p : MatrixBrownianPast n u => (f p).2) := by
    apply measurable_pi_iff.mpr
    intro q
    exact (Complex.continuous_re.measurable.comp ((measurable_pi_apply q.val.2).comp
      ((measurable_pi_apply q.val.1).comp (measurable_pi_apply (⟨t, htu⟩ : Iic u))))).sub
      (Complex.continuous_re.measurable.comp ((measurable_pi_apply q.val.2).comp
        ((measurable_pi_apply q.val.1).comp (measurable_pi_apply (⟨s, hst.trans htu⟩ : Iic u)))))
  exact ((measurable_scaledGOEDiagonal n 1).comp (measurable_stateConjugation hU)).comp
    (hFst.prodMk hSnd)

/-- On a deterministic ordered grid, fresh GOE noise in any measurable frame of the past gives
independent Gaussian diagonal increments with the same variances as the real Dyson drivers. -/
theorem matrixBrownianRotatedDiagonal_grid_laws {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (U : ∀ j, MatrixBrownianPast n (t j) → Matrix.orthogonalGroup (Fin n) ℝ)
    (hU : ∀ j, Measurable (U j)) :
    let Z (j : ℕ) := matrixBrownianRotatedDiagonal B H₀ (t j) (t (j+1)) (U j)
    iIndepFun Z P ∧ ∀ j, HasLaw (Z j) (Measure.pi fun _ : Fin n => gaussianReal 0
      (⟨2*↑(t (j+1) - t j : ℝ≥0) / (n : ℝ), by positivity⟩ : NNReal)) P := by
  intro Z
  let Past (j : ℕ) (ω : Ω) (u : Iic (t j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let Γ (j : ℕ) := Measure.pi fun _ : Fin n => gaussianReal 0
    (⟨2*↑(t (j+1) - t j : ℝ≥0) / (n : ℝ), by positivity⟩ : NNReal)
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  have hJoint (j : ℕ) : HasLaw (fun ω => (Past j ω, Z j ω)) ((P.map (Past j)).prod (Γ j)) P :=
    hasLaw_matrixBrownian_past_and_rotatedDiagonal hB hInd H₀ (ht (Nat.le_succ j)) (hU j)
  have hPast (j : ℕ) : AEMeasurable (Past j) P :=
    measurable_fst.comp_aemeasurable (hJoint j).aemeasurable
  have hMarg (j : ℕ) : HasLaw (Z j) (Γ j) P := by
    let _ : IsProbabilityMeasure (P.map (Past j)) :=
      (Measure.isProbabilityMeasure_map_iff (hPast j)).2 inferInstance
    let _ : IsProbabilityMeasure (Γ j) := by
      unfold Γ
      exact @Measure.pi.instIsProbabilityMeasure _ _ _ _ _
        (fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _)
    have hSnd : HasLaw Prod.snd (Γ j) ((P.map (Past j)).prod (Γ j)) := by
      refine ⟨measurable_snd.aemeasurable, ?_⟩
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact hSnd.comp (hJoint j)
  have hIndependent (j : ℕ) : IndepFun (Past j) (Z j) P :=
    (indepFun_iff_map_prod_eq_prod_map_map (hPast j) (hMarg j).aemeasurable).2
      (by rw [(hMarg j).map_eq]; exact (hJoint j).map_eq)
  refine ⟨iIndepFun_of_indepFun_past ?_, hMarg⟩
  intro j
  let extract (p : MatrixBrownianPast n (t j)) (k : Iio j) :=
    let e := ht (Nat.le_succ k.val)
    let d := ht (Nat.succ_le_of_lt k.property)
    let q : MatrixBrownianPast n (t k.val) := fun u => p ⟨u.val, u.property.trans (e.trans d)⟩
    let inc := realUpperEntries (p ⟨t (k.val+1), d⟩ - p ⟨t k.val, e.trans d⟩)
    scaledGOEDiagonal 1 (orthogonalConjugation (U k.val q) inc)
  have hEx : Measurable extract := Measurable.of_eval fun k =>
    measurable_matrixBrownian_rotatedDiagonal_from_past
      (ht (Nat.le_succ k.val)) (ht (Nat.succ_le_of_lt k.property)) (hU k.val)
  exact (hIndependent j).symm.comp (φ := id) (ψ := extract) measurable_id hEx


/-- The joint law of every finite deterministic grid prefix is the exact product
of its independent Gaussian diagonal increment laws. -/
theorem hasLaw_matrixBrownianRotatedDiagonal_grid_prefix {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t)
    (U : ∀ j, MatrixBrownianPast n (t j) → Matrix.orthogonalGroup (Fin n) ℝ)
    (hU : ∀ j, Measurable (U j)) (m : ℕ) :
    HasLaw (fun (ω : Ω) (j : Fin m) => matrixBrownianRotatedDiagonal B H₀ (t j.val) (t (j.val+1)) (U j.val) ω)
      (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0
        (⟨2*↑(t (j.val+1) - t j.val : ℝ≥0) / (n : ℝ), by positivity⟩ : NNReal)) P := by
  obtain ⟨hI, hMarg⟩ := matrixBrownianRotatedDiagonal_grid_laws hB hInd H₀ t ht U hU
  exact iIndepFun.hasLaw_pi (fun j : Fin m => hMarg j.val)
    (iIndepFun.precomp (g := Fin.val) Fin.val_injective hI)

/-- The matrix history at the first time is independent of the rotated diagonal observations
on the whole deterministic grid prefix. Each new observation is independent of the
history through its left endpoint, which contains the initial history and every preceding
observation. -/
theorem indepFun_matrixBrownianPast_rotatedDiagonal_grid_prefix {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (U : ∀ j, MatrixBrownianPast n (t j) → Matrix.orthogonalGroup (Fin n) ℝ)
    (hU : ∀ j, Measurable (U j)) (m : ℕ) :
    IndepFun (fun ω (u : Iic (t 0)) => TauCeti.Probability.matrixBrownian 1 n H₀ B u ω)
      (fun ω (j : Fin m) => matrixBrownianRotatedDiagonal B H₀ (t j.val) (t (j.val+1)) (U j.val) ω) P := by
  classical
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  let Past (j : ℕ) (ω : Ω) (u : Iic (t j)) := TauCeti.Probability.matrixBrownian 1 n H₀ B u ω
  let Z (j : ℕ) := matrixBrownianRotatedDiagonal B H₀ (t j) (t (j+1)) (U j)
  let Γ (j : ℕ) := Measure.pi fun _ : Fin n => gaussianReal 0
    (⟨2*↑(t (j+1) - t j : ℝ≥0) / (n : ℝ), by positivity⟩ : NNReal)
  have hJoint (j : ℕ) : HasLaw (fun ω => (Past j ω, Z j ω)) ((P.map (Past j)).prod (Γ j)) P :=
    hasLaw_matrixBrownian_past_and_rotatedDiagonal hB hInd H₀ (ht (Nat.le_succ j)) (hU j)
  have hPast (j : ℕ) : AEMeasurable (Past j) P :=
    measurable_fst.comp_aemeasurable (hJoint j).aemeasurable
  have hMarg (j : ℕ) : HasLaw (Z j) (Γ j) P :=
    (matrixBrownianRotatedDiagonal_grid_laws hB hInd H₀ t ht U hU).2 j
  have hIndJ (j : ℕ) : IndepFun (Past j) (Z j) P :=
    (indepFun_iff_map_prod_eq_prod_map_map (hPast j) (hMarg j).aemeasurable).2 (by
      rw [(hMarg j).map_eq]; exact (hJoint j).map_eq)
  let Y := MatrixBrownianPast n (t 0) × (Fin n → ℝ)
  let E : ℕ → Ω → Y
    | 0 => fun ω => (Past 0 ω, 0)
    | j+1 => fun ω => (0, Z j ω)
  have hEmeas (j : ℕ) : AEMeasurable (E j) P := by
    cases j with
    | zero => exact (hPast 0).prodMk aemeasurable_const
    | succ j => exact aemeasurable_const.prodMk (hMarg j).aemeasurable
  have hE : iIndepFun E P := by
    apply iIndepFun_of_indepFun_past
    intro j
    cases j with
    | zero =>
      have hEq : (fun ω (k : Iio (0 : ℕ)) => E k ω) = fun _ => (0 : Iio (0 : ℕ) → Y) := by
        funext ω k
        exact (Nat.not_lt_zero _ k.property).elim
      rw [hEq]
      exact indepFun_const_right (E 0) 0
    | succ j =>
      let R (p : MatrixBrownianPast n (t j)) (u : Iic (t 0)) :=
        p ⟨u.val, u.property.trans (ht (Nat.zero_le j))⟩
      have hR : Measurable R := Measurable.of_eval fun u => measurable_pi_apply _
      let prev (k : Iio j) (p : MatrixBrownianPast n (t j)) :=
        let e := ht (Nat.le_succ k.val)
        let d := ht (Nat.succ_le_of_lt k.property)
        let q : MatrixBrownianPast n (t k.val) := fun u => p ⟨u.val, u.property.trans (e.trans d)⟩
        let inc := realUpperEntries (p ⟨t (k.val+1), d⟩ - p ⟨t k.val, e.trans d⟩)
        scaledGOEDiagonal 1 (orthogonalConjugation (U k.val q) inc)
      have hPrev (k : Iio j) : Measurable (prev k) := measurable_matrixBrownian_rotatedDiagonal_from_past
        (ht (Nat.le_succ k.val)) (ht (Nat.succ_le_of_lt k.property)) (hU k.val)
      have hBefore (k : Iio (j+1)) (hk : k.val ≠ 0) : k.val-1 ∈ Iio j := by
        change k.val-1 < j
        have hkj : k.val < j+1 := k.property
        omega
      let read (p : MatrixBrownianPast n (t j)) (k : Iio (j+1)) : Y :=
        if hk : k.val = 0 then (R p, 0)
        else (0, prev ⟨k.val-1, hBefore k hk⟩ p)
      have hRead : Measurable read := by
        apply Measurable.of_eval
        intro k
        by_cases hk : k.val = 0
        · simpa only [read, dite_eq_left hk] using hR.prodMk (measurable_const (a := (0 : Fin n → ℝ)))
        · simpa only [read, dite_eq_right hk] using
            (measurable_const (a := (0 : MatrixBrownianPast n (t 0)))).prodMk
              (hPrev ⟨k.val-1, hBefore k hk⟩)
      have hRead_eq : read ∘ Past j = fun ω (k : Iio (j+1)) => E k ω := by
        funext ω k
        cases hk : k.val with
        | zero => simp only [Function.comp_apply, read, hk, dite_eq_left rfl, E]; rfl
        | succ k' => simp only [Function.comp_apply, read, hk, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, E]; rfl
      let tag (z : Fin n → ℝ) : Y := (0,z)
      have hTag : Measurable tag := measurable_const.prodMk measurable_id
      have h := (hIndJ j).symm.comp hTag hRead
      rw [hRead_eq] at h
      exact h
  let S : Finset ℕ := {0}
  let T : Finset ℕ := (Finset.range m).image Nat.succ
  have hST : Disjoint S T := Finset.disjoint_singleton_left.2 (by simp [T])
  let a (p : S → Y) := (p ⟨0, by simp [S]⟩).1
  let b (p : T → Y) (j : Fin m) := (p ⟨j.val+1,
    Finset.mem_image.2 ⟨j.val, Finset.mem_range.2 j.isLt, rfl⟩⟩).2
  have ha : Measurable a := measurable_fst.comp (measurable_pi_apply _)
  have hb : Measurable b := Measurable.of_eval fun j => measurable_snd.comp (measurable_pi_apply _)
  exact (hE.indepFun_finset₀ S T hST hEmeas).comp ha hb

end LevyProbe
