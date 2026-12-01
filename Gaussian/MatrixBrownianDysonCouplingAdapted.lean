module

public import Gaussian.MatrixBrownianDysonWindowCoupling
public import Gaussian.MatrixBrownianRankDriverAdapted

/-! Nonanticipation and future-noise independence on the actual common-driver product space. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

section ProductPast

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
  (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
  (x : UpperEntries n) {s : ℝ≥0} (hs : 0 < s)
  {W : Fin n → ℝ≥0 → Ω → ℝ}
  (hMod : ∀ t i, (fun ω => Real.sqrt ((n:ℝ)/2) *
    matrixBrownianRankEndpointProcess hB hInd x hs t ω i) =ᵐ[P] W i t)

include hB hInd hs hMod

/-- The future joint Brownian rank increments are independent of the pair consisting of the
entire earlier matrix history and the independent GOE sample. -/
theorem indepFun_matrixBrownianProductPast_rankDriver_increments {r : ℝ≥0}
    (t : ℕ → ℝ≥0) (ht : Monotone t) (hr : r ≤ t 0) (m : ℕ) :
    let H₀ := (symmetricFill x).map Complex.ofReal
    let Past (ω : Ω) (v : Iic (s+r)) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
    IndepFun (fun p : Ω × UpperEntries n => (Past p.1,p.2))
      (fun p (j : Fin m) i => W i (t (j.val+1)) p.1 - W i (t j.val) p.1) (P.prod (goe n)) := by
  intro H₀ Past
  let F (ω : Ω) (j : Fin m) (i : Fin n) := W i (t (j.val+1)) ω - W i (t j.val) ω
  let R := matrixBrownianRestrictPast (n:=n) (s:=s+r) (t:=s+t 0) (add_le_add_right hr s)
  have hR : Measurable R := measurable_matrixBrownianRestrictPast _
  have hI : IndepFun Past F P :=
    (indepFun_matrixBrownianPast_rankContinuousDriver_increments hB hInd x hs hMod t ht m).comp hR measurable_id
  have hPast : AEMeasurable Past P := measurable_fst.comp_aemeasurable
    (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ (s+r) 0).aemeasurable
  have hF : AEMeasurable F P :=
    (hasLaw_matrixBrownianRankContinuousDriver_standardIncrements hB hInd x hs hMod t ht m).aemeasurable
  exact indepFun_prodStarts_signal hPast measurable_id.aemeasurable hF hI (Q:=goe n)

/-- At every deterministic time, the entire coupled solution prefix is measurably determined by
the matrix history through that time and the new independent GOE start. -/
theorem exists_matrixBrownianDysonGOEWindowCoupling_prefix_pastFactor {r T : ℝ≥0}
    (hrT : r ≤ T) {C : Ω → DysonWindowPath n T}
    (hCW : ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ),
      C ω t = Real.sqrt (2/(n:ℝ)) • (fun i => W i t.val.toNNReal ω))
    {S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T}
    (hS : DysonGOEWindowCoupling P (matrixBrownianShiftedEigenvalues B x s 0) C S)
    {α : ℝ} (hα : α ∈ Icc 0 1) :
    let H₀ := (symmetricFill x).map Complex.ofReal
    let D := dysonGOEInterpolatedStart (matrixBrownianShiftedEigenvalues B x s 0) α
    let Past (ω : Ω) (v : Iic (s+r)) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
    ∃ F : MatrixBrownianPast n (s+r) × UpperEntries n → DysonWindowPath n r, Measurable F ∧
      (fun p : Ω × UpperEntries n =>
        restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hrT) (S (D p,C p.1))) =ᵐ[P.prod (goe n)]
        (fun p => F (Past p.1,p.2)) := by
  intro H₀ D Past
  let hr : (r:ℝ) ≤ T := by exact_mod_cast hrT
  obtain ⟨J,hJ,hCJ⟩ :=
    exists_matrixBrownianRankContinuousDriver_prefix_pastFactor hB hInd x hs hMod hrT hCW
  obtain ⟨V,hV,hVSol⟩ := exists_dysonWindowSolution_of_prefix (n:=n) (NNReal.coe_nonneg r)
  let R := matrixBrownianRestrictPast (n:=n) (s:=s) (t:=s+r) le_self_add
  let L := ascendingGOEEigenvalue ∘ matrixBrownianPastUpper ∘ R
  have hEig := (continuous_ascendingGOEEigenvalues n).measurable
  have hL : Measurable L := hEig.comp (measurable_matrixBrownianPastUpper.comp (measurable_matrixBrownianRestrictPast _))
  let A (p : MatrixBrownianPast n (s+r) × UpperEntries n) :=
    dysonInterpolateInitial α (L p.1) (ascendingGOEEigenvalue p.2)
  have hA : Measurable A := (continuous_dysonInterpolateInitial α).measurable.comp
    ((hL.comp measurable_fst).prodMk (hEig.comp measurable_snd))
  let F (p : MatrixBrownianPast n (s+r) × UpperEntries n) := V (A p,J p.1)
  have hF : Measurable F := hV.comp (hA.prodMk (hJ.comp measurable_fst))
  refine ⟨F,hF,?_⟩
  have hPr : MeasurePreserving (Prod.fst : Ω × UpperEntries n → Ω) (P.prod (goe n)) P :=
    measurePreserving_fst
  filter_upwards [hS.solution hα,hPr.quasiMeasurePreserving.ae hCJ] with p hp hcp
  change restrictDysonWindowPath hr (S (D p,C p.1)) = F (Past p.1,p.2)
  change restrictDysonWindowPath hr (C p.1) = J (Past p.1) at hcp
  have hD : D p = A (Past p.1,p.2) := by
    unfold D A dysonGOEInterpolatedStart L
    simp only [matrixBrownianShiftedEigenvalues,matrixBrownianShiftedUpper,Real.toNNReal_zero,add_zero]
    rfl
  rw [hVSol hr hp,hcp]
  change V (D p,J (Past p.1)) = F (Past p.1,p.2)
  rw [hD]

end ProductPast

end LevyProbe
