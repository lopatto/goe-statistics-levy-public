module

public import Gaussian.BrownianIndependentVectorIncrements
import TauCeti.Probability.HasLaw
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Brownian path laws on a larger probability carrier. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- Pulling a scalar Brownian motion back along a measure-preserving map
preserves all finite-dimensional laws and its path continuity. -/
theorem isBrownianReal_comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f P Q) {B : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B Q) :
    IsBrownianReal (fun t ω => B t (f ω)) P := by
  exact ⟨⟨fun I => (hB.hasLaw I).fun_comp hf.hasLaw⟩,hf.quasiMeasurePreserving.ae hB.cont⟩

private theorem aemeasurable_brownianWholePath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) : AEMeasurable (fun ω t => B t ω) P := by
  classical
  let X (ω : Ω) : C(ℝ≥0,ℝ) := if h : Continuous (fun t => B t ω) then ⟨_,h⟩ else 0
  have hX : (fun ω => (X ω : ℝ≥0 → ℝ)) =ᵐ[P] (fun ω t => B t ω) := by
    filter_upwards [hB.cont] with ω hω
    simp only [X,dite_eq_left hω,ContinuousMap.coe_mk]
  have hEval (t : ℝ≥0) : AEMeasurable (fun ω => X ω t) P :=
    (hB.aemeasurable t).congr (hX.mono fun ω h => (congrFun h t).symm)
  have hM : AEMeasurable X P := ContinuousMap.aemeasurable_iff_eval.2 hEval
  exact ((Measurable.of_eval (ContinuousMap.measurable_eval (Y:=ℝ))).comp_aemeasurable hM).congr hX

/-- The entire finite family of independent continuous Brownian paths may be
pulled back along a measure-preserving map. -/
theorem iIndepFun_brownian_comp_measurePreserving {Ω Ω' ι : Type*}
    [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P]
    {f : Ω → Ω'} (hf : MeasurePreserving f P Q) {B : ι → ℝ≥0 → Ω' → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) Q) (hInd : iIndepFun (fun i ω t => B i t ω) Q) :
    iIndepFun (fun i ω t => B i t (f ω)) P := by
  let X (i : ι) (ω : Ω') (t : ℝ≥0) := B i t ω
  have hX (i : ι) : AEMeasurable (X i) Q := aemeasurable_brownianWholePath (hB i)
  have hX' (i : ι) : AEMeasurable (X i ∘ f) P := (hX i).comp_quasiMeasurePreserving hf.quasiMeasurePreserving
  have hMapAll : P.map ((fun ω i => X i ω) ∘ f) = Q.map (fun ω i => X i ω) :=
    ((hasLaw_map (aemeasurable_pi_iff.2 hX)).comp hf.hasLaw).map_eq
  have hMap (i : ι) : P.map (X i ∘ f) = Q.map (X i) :=
    ((hasLaw_map (hX i)).comp hf.hasLaw).map_eq
  change iIndepFun (fun i => X i ∘ f) P
  apply (iIndepFun_iff_map_fun_eq_pi_map hX').2
  change P.map ((fun ω i => X i ω) ∘ f) = _
  rw [hMapAll,hInd.map_fun_eq_pi_map hX]
  congr 1
  funext i
  exact (hMap i).symm

end LevyProbe
