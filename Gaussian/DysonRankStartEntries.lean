module

public import Gaussian.DysonRankFilteredDriver
public import Gaussian.MatrixBrownianDysonWindowCoupling

/-! The actual primary and GOE starting matrices are observed at the smoothing anchor. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The two upper-coordinate inputs of the coupled Dyson window before the
common driver has evolved. -/
def dysonRankProductStartEntries {Ω : Type*} {n : ℕ}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (x : UpperEntries n) (s : ℝ≥0)
    (p : Ω × UpperEntries n) : UpperEntries n × UpperEntries n :=
  (matrixBrownianShiftedUpper B x s 0 p.1,p.2)

/-- Read the two starting matrices from the original history at any later date. -/
def dysonRankProductStartEntriesFromPast {n : ℕ} {s r : ℝ≥0}
    (p : MatrixBrownianPast n (s+r) × UpperEntries n) : UpperEntries n × UpperEntries n :=
  (matrixBrownianPastUpper (matrixBrownianRestrictPast (n:=n) (s:=s) (t:=s+r) le_self_add p.1),p.2)

theorem measurable_dysonRankProductStartEntriesFromPast {n : ℕ} {s r : ℝ≥0} :
    Measurable (dysonRankProductStartEntriesFromPast (n:=n) (s:=s) (r:=r)) := by
  exact (measurable_matrixBrownianPastUpper.comp
    ((measurable_matrixBrownianRestrictPast _).comp measurable_fst)).prodMk measurable_snd

theorem dysonRankProductStartEntries_eq_of_past {Ω : Type*} {n : ℕ}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (x : UpperEntries n) (s r : ℝ≥0) :
    dysonRankProductStartEntries B x s =
      dysonRankProductStartEntriesFromPast ∘ dysonRankProductPast B x s r := by
  funext p
  simp only [dysonRankProductStartEntries,Function.comp_def,matrixBrownianShiftedUpper,
    Real.toNNReal_zero,add_zero]
  rfl

/-- The starting matrices retain their product law on the actual common-driver carrier. -/
theorem hasLaw_dysonRankProductStartEntries {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (x : UpperEntries n) (s : ℝ≥0) :
    HasLaw (dysonRankProductStartEntries B x s) ((gaussianFrom x (s:ℝ)).prod (goe n))
      (P.prod (goe n)) := by
  let A := matrixBrownianShiftedUpper B x s 0
  have hA : HasLaw A (gaussianFrom x (s:ℝ)) P := by
    have hEq : A = fun ω => realUpperEntries
        (TauCeti.Probability.matrixBrownian 1 n ((symmetricFill x).map Complex.ofReal) B s ω) := by
      funext ω
      simp only [A,matrixBrownianShiftedUpper,Real.toNNReal_zero,add_zero]
    rw [hEq]
    exact hasLaw_realUpperEntries_matrixBrownian (fun ij => (hB ij).toIsPreBrownianReal) hInd x s
  have hPr : MeasurePreserving (Prod.fst : Ω × UpperEntries n → Ω) (P.prod (goe n)) P :=
    measurePreserving_fst
  have hm : AEMeasurable (Prod.map A (id : UpperEntries n → UpperEntries n)) (P.prod (goe n)) := by
    exact (hA.aemeasurable.comp_quasiMeasurePreserving hPr.quasiMeasurePreserving).prodMk
      measurable_snd.aemeasurable
  refine ⟨hm,?_⟩
  change (P.prod (goe n)).map (Prod.map A id) = _
  rw [← Measure.map_prod_map_of_aemeasurable _ _ hA.aemeasurable measurable_id.aemeasurable,
    hA.map_eq,Measure.map_id]

/-- The raw paired history is a.e. measurable even if a Brownian realization was
supplied only up to its measured law. -/
theorem aemeasurable_dysonRankProductPast {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (x : UpperEntries n) (s r : ℝ≥0) :
    AEMeasurable (dysonRankProductPast B x s r) (P.prod (goe n)) := by
  let H := (symmetricFill x).map Complex.ofReal
  let F (ω : Ω) (u : Iic (s+r)) := TauCeti.Probability.matrixBrownian 1 n H B u ω
  have hF : AEMeasurable F P := measurable_fst.comp_aemeasurable
    (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H (s+r) 0).aemeasurable
  have hPr : MeasurePreserving (Prod.fst : Ω × UpperEntries n → Ω) (P.prod (goe n)) P :=
    measurePreserving_fst
  exact (hF.comp_quasiMeasurePreserving hPr.quasiMeasurePreserving).prodMk measurable_snd.aemeasurable

end LevyProbe
