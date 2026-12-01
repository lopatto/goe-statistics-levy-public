module

public import Gaussian.ContinuousPathIncrementLaw
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! Independence from every finite increment grid gives independence from the continuous path. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace LevyProbe

/-- Restricting to a measurable event of one of two independent variables scales the law
of the other variable by exactly the event's mass. -/
theorem map_restrict_preimage_eq_smul_of_indepFun {Ω A E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace E] {P : Measure Ω}
    {X : Ω → A} {Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hI : IndepFun X Y P) {S : Set A} (hS : MeasurableSet S) :
    (P.restrict (X ⁻¹' S)).map Y = ((P.map X) S) • (P.map Y) := by
  let Q := P.restrict (X ⁻¹' S)
  have hYQ : AEMeasurable Y Q := hY.mono_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  ext V hV
  change (Q.map Y) V = _
  rw [Measure.map_apply_of_aemeasurable hYQ hV, Measure.restrict_apply₀ (hYQ.nullMeasurableSet_preimage hV),
    smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hX hS,
    Measure.map_apply_of_aemeasurable hY hV, Set.inter_comm]
  exact hI.measure_inter_preimage_eq_mul S V hS hV

/-- If every finite increment grid of a measurable, zero-started continuous path is independent
of an arbitrary measurable history, the whole continuous path is independent of that history.
The argument restricts to each history event and uses uniqueness of the continuous-path law. -/
theorem indepFun_continuousPath_of_indep_increments {T E Ω A : Type*}
    [LinearOrder T] [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → A} {F : Ω → C(T,E)} (hX : AEMeasurable X P) (hF : Measurable F)
    (t₀ : T) (ht₀ : ∀ t, t₀ ≤ t) (h₀ : ∀ᵐ ω ∂P, F ω t₀ = 0)
    (hInc : ∀ (t : ℕ → T), Monotone t → ∀ m : ℕ,
      IndepFun X (fun ω (j : Fin m) => F ω (t (j.val+1))-F ω (t j.val)) P) :
    IndepFun X F P := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hX hF.aemeasurable).2
  refine (Measure.prod_eq fun S V hS hV => ?_).symm
  let Q := P.restrict (X ⁻¹' S)
  let c := (P.map X) S
  let R := c • P
  have hQ : Q ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hR : R ≪ P := Measure.smul_absolutelyContinuous
  let _ : IsFiniteMeasure R := by
    refine ⟨?_⟩
    change (c • P) Set.univ < ⊤
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  have hmQ := h₀.filter_mono (Measure.ae_le_iff_absolutelyContinuous.2 hQ)
  have hmR := h₀.filter_mono (Measure.ae_le_iff_absolutelyContinuous.2 hR)
  have hId : IdentDistrib F F Q R := by
    refine identDistrib_continuousPath_of_increment_laws hF hF t₀ ht₀ hmQ hmR ?_
    intro t ht m
    let U (ω : Ω) (j : Fin m) := F ω (t (j.val+1))-F ω (t j.val)
    have hU : Measurable U := Measurable.of_eval fun j =>
      ((ContinuousMap.measurable_eval _).comp hF).sub ((ContinuousMap.measurable_eval _).comp hF)
    refine ⟨hU.aemeasurable,hU.aemeasurable,?_⟩
    change Q.map U = (c • P).map U
    rw [Measure.map_smul _ hU.aemeasurable]
    exact map_restrict_preimage_eq_smul_of_indepFun hX hU.aemeasurable (hInc t ht m) hS
  have he := congrArg (fun μ : Measure C(T,E) => μ V) hId.map_eq
  change (Q.map F) V = ((c • P).map F) V at he
  rw [Measure.map_apply hF hV, Measure.map_smul _ hF.aemeasurable, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hF hV)] at he
  rw [Measure.map_apply_of_aemeasurable (hX.prodMk hF.aemeasurable) (hS.prod hV)]
  have hPre : (fun ω => (X ω,F ω)) ⁻¹' (S ×ˢ V) = F ⁻¹' V ∩ X ⁻¹' S := by
    ext ω
    simp [and_comm]
  rw [hPre]
  exact he

end LevyProbe
