module

public import Gaussian.MatrixBrownianDysonEigenvalueLimit
public import Gaussian.MatrixBrownianLaw

/-! The actual label-one endpoint has the native deformed Gaussian law at its full variance time. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- At every nonnegative increment, the shifted matrix is exactly the
deformed Gaussian matrix at total variance time. -/
theorem hasLaw_matrixBrownianShiftedUpper
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (D : UpperEntries n) (s : ℝ≥0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (matrixBrownianShiftedUpper B D s t) (gaussianFrom D ((s : ℝ)+t)) P := by
  have hLaw := hasLaw_realUpperEntries_matrixBrownian (fun ij => (hB ij).toIsPreBrownianReal)
    hInd D (s+t.toNNReal)
  rwa [NNReal.coe_add,Real.coe_toNNReal _ ht] at hLaw

/-- The positive-time shifted rank vector has the Gaussian law at the sum
of the initial time and the physical variance-time increment. -/
theorem hasLaw_matrixBrownianShiftedEigenvalues
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (D : UpperEntries n) (s : ℝ≥0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (matrixBrownianShiftedEigenvalues B D s t) (((gaussianFrom D ((s : ℝ)+t)).map
      ascendingGOEEigenvalue)) P := by
  have hLaw := hasLaw_matrixBrownianShiftedUpper hB hInd D s ht
  have hEig : HasLaw (ascendingGOEEigenvalue : UpperEntries n → Fin n → ℝ)
      ((gaussianFrom D ((s : ℝ)+t)).map ascendingGOEEigenvalue) (gaussianFrom D ((s : ℝ)+t)) :=
    ⟨(continuous_ascendingGOEEigenvalues n).measurable.aemeasurable,rfl⟩
  exact hEig.fun_comp hLaw

/-- The almost-sure label-one agreement on the simultaneous carrier keeps
the same exact native Gaussian law at each fixed physical time. -/
theorem hasLaw_dyson_labelOne_endpoint_of_shiftedAgreement
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (D : UpperEntries n) (s : ℝ≥0)
    {t : ℝ} (ht : 0 ≤ t) {Z : Ω × UpperEntries n → Fin n → ℝ}
    (hZ : Z =ᵐ[P.prod (goe n)] fun ω => matrixBrownianShiftedEigenvalues B D s t ω.1) :
    HasLaw Z ((gaussianFrom D ((s : ℝ)+t)).map ascendingGOEEigenvalue) (P.prod (goe n)) := by
  have hProj : MeasurePreserving (Prod.fst : Ω × UpperEntries n → Ω) (P.prod (goe n)) P :=
    measurePreserving_fst
  have hProjLaw : HasLaw (Prod.fst : Ω × UpperEntries n → Ω) P (P.prod (goe n)) :=
    ⟨hProj.measurable.aemeasurable,hProj.map_eq⟩
  exact ((hasLaw_matrixBrownianShiftedEigenvalues hB hInd D s ht).fun_comp hProjLaw).congr hZ

end LevyProbe
