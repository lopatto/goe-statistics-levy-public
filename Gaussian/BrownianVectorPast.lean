module

public import Gaussian.BrownianIndependentVectorIncrements
public import Gaussian.DysonCouplingProduct
public import TauCeti.Probability.Independence.Pi

/-! Future vector increments are jointly independent of every rank's complete past. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The individual raw paths restricted at the same deterministic time. -/
def brownianVectorPast {Ω ι : Type*} (B : ι → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    ι → Iic s → ℝ := fun i t => B i t ω

/-- Coordinate independence and the scalar Brownian past law combine to
give independence of the full vector past and the entire future increments. -/
theorem indepFun_brownianVectorShift_past {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsPreBrownianReal (B i) P)
    (hInd : iIndepFun (fun i ω t => B i t ω) P) (hM : ∀ i t, Measurable (B i t)) (s : ℝ≥0) :
    IndepFun (fun ω i t => B i (s+t) ω-B i s ω) (brownianVectorPast B s) P := by
  let F (i : ι) (ω : Ω) (t : ℝ≥0) := B i (s+t) ω-B i s ω
  let G (i : ι) (ω : Ω) (t : Iic s) := B i t ω
  have hF (i : ι) : Measurable (F i) := Measurable.of_eval fun t =>
    (hM i (s+t)).sub (hM i s)
  have hG (i : ι) : Measurable (G i) := Measurable.of_eval fun t => hM i t
  have hp (i : ι) : IndepFun (F i) (G i) P := (hB i).indepFun_shift s
  let J (f : ℝ≥0 → ℝ) := ((fun t : ℝ≥0 => f (s+t)-f s),fun (t : Iic s) => f t)
  have hJ : Measurable J := by unfold J; fun_prop
  exact iIndepFun.indepFun_pi_of_indepFun (fun i => (hF i).aemeasurable)
    (fun i => (hG i).aemeasurable) (hInd.comp (fun _ => J) (fun _ => hJ)) hp

/-- Independence remains valid along an arbitrary measure-preserving pullback.
This formulation also works when the observations are only a.e. measurable. -/
theorem indepFun_comp_of_measurePreserving {Ω Ω' X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → Ω'} (hf : MeasurePreserving f P Q) {x : Ω' → X} {y : Ω' → Y}
    (hx : AEMeasurable x Q) (hy : AEMeasurable y Q) (hInd : IndepFun x y Q) :
    IndepFun (x ∘ f) (y ∘ f) P := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (hx.comp_quasiMeasurePreserving hf.quasiMeasurePreserving)
    (hy.comp_quasiMeasurePreserving hf.quasiMeasurePreserving)).2
  have hxy := ((hasLaw_map (hx.prodMk hy)).comp hf.hasLaw).map_eq
  have hx' := ((hasLaw_map hx).comp hf.hasLaw).map_eq
  have hy' := ((hasLaw_map hy).comp hf.hasLaw).map_eq
  change P.map ((fun w => (x w,y w)) ∘ f) = (P.map (x ∘ f)).prod (P.map (y ∘ f))
  rw [hxy,hx',hy']
  exact hInd.map_prod_eq_prod_map_map hx hy

/-- Adjoining all original starting data on an independent carrier
preserves independence from the common Brownian past. -/
theorem indepFun_prodStart_brownianVectorShift {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ι → ℝ≥0 → Ω' → ℝ} (hB : ∀ i, IsPreBrownianReal (B i) Q)
    (hInd : iIndepFun (fun i ω t => B i t ω) Q) (hM : ∀ i t, Measurable (B i t)) (s : ℝ≥0) :
    IndepFun (fun p : Ω × Ω' => (brownianVectorPast B s p.2,p.1))
      (fun p i t => B i (s+t) p.2-B i s p.2) (P.prod Q) := by
  let F (w : Ω') (i : ι) (t : ℝ≥0) := B i (s+t) w-B i s w
  have hF : Measurable F := Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (hM i (s+t)).sub (hM i s)
  have hG : Measurable (brownianVectorPast B s) := Measurable.of_eval fun i =>
    Measurable.of_eval fun t => hM i t
  have hI := indepFun_prodStarts_signal hG.aemeasurable (Q:=P)
    (measurable_id.aemeasurable : AEMeasurable (id : Ω → Ω) P) hF.aemeasurable
    (indepFun_brownianVectorShift_past hB hInd hM s).symm
  exact indepFun_comp_of_measurePreserving (Measure.measurePreserving_swap (μ:=P) (ν:=Q))
    (((hG.comp measurable_fst).prodMk measurable_snd).aemeasurable)
    (hF.comp measurable_fst).aemeasurable hI

end LevyProbe
