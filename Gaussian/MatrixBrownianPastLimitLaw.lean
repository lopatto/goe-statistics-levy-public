module

public import Gaussian.MatrixBrownianLinearLimitLaw
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Prod

/-! Fixed joint product laws survive limits even when the history has no path topology. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace LevyProbe

/-- Independence of a fixed measurable history and a convergent future observation survives
convergence in probability when the future law is fixed. Restriction to each history event
allows taking the limit on the metrizable observation space alone. -/
theorem hasLaw_prod_of_tendstoInMeasure_right {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MetricSpace β] [BorelSpace β]
    {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure β} [IsFiniteMeasure ν]
    {X : Ω → α} {F : ℕ → Ω → β} {Y : Ω → β} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P)
    (hT : TendstoInMeasure P F atTop Y)
    (hLaw : ∀ k, HasLaw (fun ω => (X ω, F k ω)) ((P.map X).prod ν) P) :
    HasLaw (fun ω => (X ω, Y ω)) ((P.map X).prod ν) P := by
  obtain ⟨u, hu, hLim⟩ := hT.exists_seq_tendsto_ae
  refine ⟨hX.prodMk hY, (Measure.prod_eq fun A C hA hC => ?_).symm⟩
  let Q := P.restrict (X ⁻¹' A)
  let d := (P.map X) A
  have hQP : Q ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hF (k : ℕ) : HasLaw (F k) (d • ν) Q := by
    let J (ω : Ω) := (X ω, F k ω)
    let D : Set (α × β) := A ×ˢ Set.univ
    have hJD : J ⁻¹' D = X ⁻¹' A := by ext ω; simp [J,D]
    have hJ : HasLaw J (((P.map X).prod ν).restrict D) Q := by
      refine ⟨(hLaw k).aemeasurable.mono_ac hQP, ?_⟩
      change (P.restrict (X ⁻¹' A)).map J = _
      rw [← hJD, ← Measure.restrict_map_of_aemeasurable (hLaw k).aemeasurable
        (hA.prod MeasurableSet.univ), (hLaw k).map_eq]
    have hSnd : HasLaw (Prod.snd : α × β → β) (d • ν) (((P.map X).prod ν).restrict D) := by
      refine ⟨measurable_snd.aemeasurable, ?_⟩
      rw [← Measure.restrict_prod_eq_prod_univ, Measure.map_snd_prod, Measure.restrict_apply_univ]
    exact hSnd.comp hJ
  have hAE : ∀ᵐ ω ∂Q, Tendsto (fun k => F (u k) ω) atTop (𝓝 (Y ω)) :=
    hLim.filter_mono (Measure.ae_le_iff_absolutelyContinuous.2 hQP)
  have hYQ := HasLaw.of_ae_tendsto_metrizable (Eventually.of_forall fun k => hF (u k)) hAE
  have heq := congrArg (fun ρ : Measure β => ρ C) hYQ.map_eq
  rw [Measure.map_apply_of_aemeasurable hYQ.aemeasurable hC, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀ (hYQ.aemeasurable.nullMeasurableSet_preimage hC)] at heq
  rw [Measure.map_apply_of_aemeasurable (hX.prodMk hY) (hA.prod hC)]
  have hPre : (fun ω => (X ω, Y ω)) ⁻¹' (A ×ˢ C) = Y ⁻¹' C ∩ X ⁻¹' A := by
    ext ω
    simp [and_comm]
  rw [hPre]
  exact heq

end LevyProbe
