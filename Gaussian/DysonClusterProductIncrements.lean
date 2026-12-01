module

public import Gaussian.DysonClusterRestrictedNoise
public import Gaussian.MatrixBrownianDysonCouplingAdapted

/-! One-cell cluster noise on the original full matrix-history plus GOE product carrier. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- Every deterministic cell of the actual common rank driver has independent
Gaussian coordinates on any subset of labels, independently of the full matrix
history at the left date and the independent GOE start. -/
theorem hasLaw_indepFun_matrixBrownianProductPast_clusterIncrement
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hIB : iIndepFun (fun ij ω t => B ij t ω) P)
    (x : UpperEntries n) {s : ℝ≥0} (hs : 0 < s) {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hMod : ∀ t i, (fun w => Real.sqrt ((n:ℝ)/2)*
      matrixBrownianRankEndpointProcess hB hIB x hs t w i) =ᵐ[P] W i t)
    {u v : ℝ≥0} (hu : u ≤ v) (e : ι ↪ Fin n) (σ : ℝ) :
    let H₀ := (symmetricFill x).map Complex.ofReal
    let Past (p : Ω × UpperEntries n) :=
      ((fun q : Iic (s+u) => TauCeti.Probability.matrixBrownian 1 n H₀ B q p.1),p.2)
    let Δ (p : Ω × UpperEntries n) (i : ι) := σ*(W (e i) v p.1-W (e i) u p.1)
    HasLaw Δ (Measure.pi fun _ : ι => gaussianReal 0 ⟨σ^2*((v-u:ℝ≥0):ℝ),by positivity⟩)
      (P.prod (goe n)) ∧ IndepFun Past Δ (P.prod (goe n)) := by
  intro H₀ Past Δ
  let t (k : ℕ) : ℝ≥0 := if k=0 then u else v
  have ht₀ : t 0 = u := by simp [t]
  have ht₁ : t 1 = v := by simp [t]
  have ht : Monotone t := by
    intro i j hij
    by_cases hi : i=0
    · subst i
      by_cases hj : j=0
      · simp [hj]
      · simpa only [ht₀,t,ite_eq_right hj] using hu
    · have hj : j ≠ 0 := fun h => hi (Nat.eq_zero_of_le_zero (h ▸ hij))
      simp only [t,ite_eq_right hi,ite_eq_right hj,le_rfl]
  let ν (j : Fin 1) := Measure.pi fun _ : Fin n => gaussianReal 0 (t (j.val+1)-t j.val)
  let z : Fin 1 := 0
  have hGrid := hasLaw_matrixBrownianRankContinuousDriver_standardIncrements hB hIB x hs hMod t ht 1
  have hEval := (measurePreserving_eval ν z).hasLaw.comp hGrid
  have hz : z.val = 0 := rfl
  have hX : HasLaw (fun w i => W i v w-W i u w)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (v-u)) P := by
    change HasLaw (fun w i => W i (t (z.val+1)) w-W i (t z.val) w) (ν z) P at hEval
    simpa only [ν,hz,zero_add,ht₀,ht₁] using hEval
  have hPr : MeasurePreserving (Prod.fst : Ω × UpperEntries n → Ω) (P.prod (goe n)) P :=
    measurePreserving_fst
  have hXProd : HasLaw (fun (p : Ω × UpperEntries n) i => W i v p.1-W i u p.1)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (v-u)) (P.prod (goe n)) := hX.comp hPr.hasLaw
  refine ⟨hasLaw_centeredGaussianVec_restrict_scale hXProd e σ,?_⟩
  have hI := indepFun_matrixBrownianProductPast_rankDriver_increments hB hIB x hs hMod t ht ht₀.ge 1
  have hEvalM : Measurable (fun x : Fin 1 → Fin n → ℝ => x z) := measurable_pi_apply z
  have hIRow := hI.comp measurable_id hEvalM
  have hIP : IndepFun Past (fun (p : Ω × UpperEntries n) i => W i v p.1-W i u p.1) (P.prod (goe n)) := by
    change IndepFun Past (fun (p : Ω × UpperEntries n) i =>
      W i (t (z.val+1)) p.1-W i (t z.val) p.1) (P.prod (goe n)) at hIRow
    simpa only [hz,zero_add,ht₀,ht₁] using hIRow
  simpa only [Function.id_comp] using indepFun_centeredGaussianVec_restrict_scale hIP id measurable_id e σ

end LevyProbe
