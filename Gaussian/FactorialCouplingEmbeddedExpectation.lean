module

public import Gaussian.FactorialCouplingEmbedded
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Fixed-energy transfer through a rank embedding on a probability carrier. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

private theorem integrable_orderedFactorialSum_of_bound
    {n k : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω → Fin n → ℝ} (hx : AEMeasurable x μ)
    {F : (Fin k → ℝ) → E} (hF : Continuous F) {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) :
    Integrable (fun ω => ∑ ρ : Fin k ↪ Fin n, F (fun i => x ω (ρ i))) μ := by
  apply integrable_finsetSum
  intro ρ _
  have hTuple : AEMeasurable (fun ω i => x ω (ρ i)) μ :=
    AEMeasurable.of_eval fun i => (measurable_pi_apply (ρ i)).comp_aemeasurable hx
  exact (integrable_const (μ := μ) B).mono'
    (hF.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable hTuple)
    (ae_of_all _ fun _ => hB _)

/-- The expected localized factorial test transfers to the enlarged spectrum
with the original active-site count. The exceptional probability is charged
using the full number of labels on each side, including ghosts. -/
theorem norm_integral_orderedFactorialSum_sub_le_of_embedded_local_coupling
    {n m k : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ] (j : Fin n ↪ Fin m)
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : AEMeasurable x μ) (hy : AEMeasurable y μ)
    {F : (Fin k → ℝ) → E} {K : ℝ≥0} (hLip : LipschitzWith K F)
    {R e B : ℝ} (he : 0 ≤ e) (hB : ∀ v, ‖F v‖ ≤ B)
    (hSupport : ∀ v i, R < |v i| → F v = 0) (sites : Finset (Fin n))
    {good : Set Ω} (hGood : MeasurableSet good)
    (hLocal : ∀ᵐ ω ∂(μ.restrict good),
      (∀ i ∉ Set.range j, R < |y ω i|) ∧
      (∀ i ∉ sites, R < |x ω i| ∧ R < |y ω (j i)|) ∧
      ∀ i ∈ sites, |x ω i-y ω (j i)| ≤ e) :
    ‖(∫ ω, ∑ ρ : Fin k ↪ Fin n, F (fun i => x ω (ρ i)) ∂μ)-
      (∫ ω, ∑ ρ : Fin k ↪ Fin m, F (fun i => y ω (ρ i)) ∂μ)‖ ≤
      (sites.card : ℝ)^k*((K : ℝ)*e)+((n : ℝ)^k+(m : ℝ)^k)*B*μ.real goodᶜ := by
  let X ω := ∑ ρ : Fin k ↪ Fin n, F (fun i => x ω (ρ i))
  let Y ω := ∑ ρ : Fin k ↪ Fin m, F (fun i => y ω (ρ i))
  let A := (sites.card : ℝ)^k*((K : ℝ)*e)
  let C := ((n : ℝ)^k+(m : ℝ)^k)*B
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hX : Integrable X μ := integrable_orderedFactorialSum_of_bound hx hLip.continuous hB
  have hY : Integrable Y μ := integrable_orderedFactorialSum_of_bound hy hLip.continuous hB
  have hPoint : ∀ᵐ ω ∂μ, ‖X ω-Y ω‖ ≤ A+goodᶜ.indicator (fun _ => C) ω := by
    filter_upwards [(ae_restrict_iff'₀ hGood.nullMeasurableSet).mp hLocal] with ω hωLocal
    by_cases hω : ω ∈ good
    · rw [indicator_of_notMem (by simpa only [mem_compl_iff, not_not] using hω),add_zero]
      exact norm_orderedFactorialSum_sub_le_of_embedded_local_coupling j hLip he hSupport sites (x ω) (y ω)
        (hωLocal hω).1 (hωLocal hω).2.1 (hωLocal hω).2.2
    · rw [indicator_of_mem (show ω ∈ goodᶜ from hω)]
      have h := (norm_sub_le (X ω) (Y ω)).trans
        (add_le_add (norm_orderedFactorialSum_le_of_bound hB (x ω))
          (norm_orderedFactorialSum_le_of_bound hB (y ω)))
      exact (h.trans_eq (show (n:ℝ)^k*B+(m:ℝ)^k*B = C by dsimp only [C]; ring)).trans
        (le_add_of_nonneg_left hA)
  have hBadInt : Integrable (goodᶜ.indicator (fun _ => C)) μ :=
    (integrable_const C).indicator hGood.compl
  change ‖(∫ ω, X ω ∂μ)-(∫ ω, Y ω ∂μ)‖ ≤ A+C*μ.real goodᶜ
  rw [← integral_sub hX hY]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hX.sub hY).norm ((integrable_const A).add hBadInt) hPoint).trans_eq ?_)
  change (∫ ω, A+goodᶜ.indicator (fun _ => C) ω ∂μ) = _
  rw [integral_add (integrable_const A) hBadInt,integral_indicator_const _ hGood.compl,smul_eq_mul]
  simp [mul_comm C]

end LevyProbe
