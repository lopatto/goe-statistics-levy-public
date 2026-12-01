module

public import Gaussian.BrownianVectorPast
public import Gaussian.DysonPastAugmentation
public import Gaussian.DysonClusterRestrictedNoise
public import TauCeti.Probability.BrownianMotion.Filtered

/-! The common padded Brownian coordinates are filtered by their whole past and the initial data. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe

/-- The full raw information consists of all earlier Brownian observations
together with the independent original starting data. -/
def dysonBrownianProductPast {Ω Ω' ι : Type*} (B : ι → ℝ≥0 → Ω' → ℝ) (s : ℝ≥0) (w : Ω × Ω') :
    (ι → Iic s → ℝ) × Ω := (brownianVectorPast B s w.2,w.1)

theorem monotone_dysonBrownianProductPast_comap {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    (B : ι → ℝ≥0 → Ω' → ℝ) :
    Monotone (fun r => MeasurableSpace.comap (dysonBrownianProductPast (Ω:=Ω) B r) inferInstance) := by
  intro s t h A hA
  obtain ⟨D,hD,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let restrict (p : (ι → Iic t → ℝ) × Ω) : (ι → Iic s → ℝ) × Ω :=
    (fun i u => p.1 i ⟨u.val,u.property.trans h⟩,p.2)
  have hR : Measurable restrict := by unfold restrict; fun_prop
  exact MeasurableSpace.measurableSet_comap.mpr ⟨restrict ⁻¹' D,hR hD,rfl⟩

/-- The ambient measurable augmentation allows a.e. equal measurable versions. -/
def dysonBrownianProductFiltration {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (B : ι → ℝ≥0 → Ω' → ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × Ω')) :=
  dysonAugmentedFiltration (P.prod Q)
    (fun r => MeasurableSpace.comap (dysonBrownianProductPast (Ω:=Ω) B r) inferInstance)
    (monotone_dysonBrownianProductPast_comap B)

/-- A measurable a.e. factor of the full raw past becomes adapted. -/
theorem measurable_dysonBrownianProductFiltration_of_pastFactor {Ω Ω' ι A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
    {P : Measure Ω} {Q : Measure Ω'} {B : ι → ℝ≥0 → Ω' → ℝ} {r : ℝ≥0}
    {f : Ω × Ω' → A} {F : (ι → Iic r → ℝ) × Ω → A}
    (hf : Measurable f) (hF : Measurable F)
    (hEq : f =ᵐ[P.prod Q] F ∘ dysonBrownianProductPast B r) :
    Measurable[dysonBrownianProductFiltration P Q B r] f := by
  apply measurable_dysonAugmentedPast_of_aeEq hf _ hEq
  intro A hA
  exact MeasurableSpace.measurableSet_comap.mpr ⟨F ⁻¹' A,hF hA,rfl⟩

/-- Gaussian increments at deterministic dates on any subset of ranks
are independent of the entire augmented starting and Brownian history. -/
theorem hasLaw_indep_brownianProduct_clusterIncrement {Ω Ω' ι κ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Fintype κ]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ι → ℝ≥0 → Ω' → ℝ} (hB : ∀ i, IsBrownianReal (B i) Q)
    (hInd : iIndepFun (fun i ω t => B i t ω) Q) (hM : ∀ i t, Measurable (B i t))
    {s t : ℝ≥0} (h : s ≤ t)
    (e : κ ↪ ι) (σ : ℝ) :
    let Δ (p : Ω × Ω') (i : κ) := σ*(B (e i) t p.2-B (e i) s p.2)
    HasLaw Δ (Measure.pi fun _ : κ => gaussianReal 0 ⟨σ^2*((t-s:ℝ≥0):ℝ),by positivity⟩)
      (P.prod Q) ∧
    Indep (MeasurableSpace.comap Δ inferInstance) (dysonBrownianProductFiltration P Q B s) (P.prod Q) := by
  intro Δ
  let E (f : ℝ≥0 → ℝ) := f t-f s
  have hE : Measurable E := (measurable_pi_apply t).sub (measurable_pi_apply s)
  have hDist : nndist t.val s.val = t-s := by
    apply NNReal.eq
    rw [coe_nndist,Real.dist_eq,NNReal.coe_sub h]
    exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
  have hMarg (i : ι) : HasLaw (fun w : Ω' => B i t w-B i s w) (gaussianReal 0 (t-s)) Q := by
    change HasLaw (B i t-B i s) (gaussianReal 0 (t-s)) Q
    simpa only [hDist] using (hB i).hasLaw_sub t s
  have hVec := (hInd.comp (fun _ => E) (fun _ => hE)).hasLaw_pi hMarg
  have hLaw := hVec.comp (measurePreserving_snd (μ:=P) (ν:=Q)).hasLaw
  refine ⟨hasLaw_centeredGaussianVec_restrict_scale hLaw e σ,?_⟩
  have hPr := indepFun_prodStart_brownianVectorShift (P:=P) (fun i => (hB i).toIsPreBrownianReal) hInd hM s
  let ev (q : ι → ℝ≥0 → ℝ) (i : κ) : ℝ := σ*q (e i) (t-s)
  have hEval : Measurable ev := by unfold ev; fun_prop
  have hIncr := hPr.comp measurable_id hEval
  have hPoint : s+(t-s)=t := add_tsub_cancel_of_le h
  have hI : IndepFun (dysonBrownianProductPast B s) Δ (P.prod Q) := by
    change IndepFun (fun p : Ω × Ω' => (brownianVectorPast B s p.2,p.1)) Δ (P.prod Q)
    simpa only [Function.id_comp,Function.comp_def,id_eq,ev,hPoint,Δ] using hIncr
  exact indep_dysonAugmentedPast_right ((IndepFun_iff_Indep _ _ _).mp hI.symm)

/-- Each globally measurable coordinate is Brownian with respect to
one filtration shared by all ranks and all independent initial data. -/
theorem isFilteredPreBrownianReal_brownianProductCoordinates {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ι → ℝ≥0 → Ω' → ℝ} (hB : ∀ i, IsBrownianReal (B i) Q)
    (hInd : iIndepFun (fun i ω t => B i t ω) Q) (hM : ∀ i t, Measurable (B i t)) (i : ι) :
    IsFilteredPreBrownianReal (dysonBrownianProductFiltration P Q B)
      (fun t (p : Ω × Ω') => B i t p.2) (P.prod Q) := by
  let ℱ := dysonBrownianProductFiltration P Q B
  let Y (t : ℝ≥0) (p : Ω × Ω') := B i t p.2
  have hf : MeasurePreserving (Prod.snd : Ω × Ω' → Ω') (P.prod Q) Q := measurePreserving_snd
  have hAda : Adapted ℱ Y := by
    intro t
    let obs (p : (ι → Iic t → ℝ) × Ω) := p.1 i ⟨t,le_rfl⟩
    have hObs : Measurable obs := by unfold obs; fun_prop
    exact measurable_dysonBrownianProductFiltration_of_pastFactor
      ((hM i t).comp measurable_snd) hObs (.rfl)
  apply hAda.isFilteredPreBrownianReal
  · exact hf.quasiMeasurePreserving.ae (hB i).eval_zero_ae_eq_zero
  · intro s t h
    have hDist : nndist t.val s.val = t-s := by
      apply NNReal.eq
      rw [coe_nndist,Real.dist_eq,NNReal.coe_sub h]
      exact abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
    have hL := ((hB i).hasLaw_sub t s).comp hf.hasLaw
    simpa only [hDist,Function.comp_def,Pi.sub_def,Y] using hL
  · intro s t h
    have hPr := indepFun_prodStart_brownianVectorShift (P:=P) (fun i => (hB i).toIsPreBrownianReal) hInd hM s
    let obs (q : ι → ℝ≥0 → ℝ) := q i (t-s)
    have hObs : Measurable obs := by unfold obs; fun_prop
    have hi : IndepFun (dysonBrownianProductPast B s) (Y t-Y s) (P.prod Q) := by
      change IndepFun (fun p : Ω × Ω' => (brownianVectorPast B s p.2,p.1)) (Y t-Y s) (P.prod Q)
      simpa only [Function.id_comp,Function.comp_def,id_eq,obs,add_tsub_cancel_of_le h,Pi.sub_def,Y] using
        hPr.comp measurable_id hObs
    exact indep_dysonAugmentedPast_right ((IndepFun_iff_Indep _ _ _).mp hi.symm)

end LevyProbe
