module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Expected stopped energies after refining the deterministic time grid. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: uniform boundedness and almost-sure convergence pass the
sampled stopped expectation estimate to the actual stopped endpoint. -/
theorem integral_shortRange_stopped_le_of_grid_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → Ω → ℝ} {a b M K C : ℝ}
    (hCont : ∀ᵐ ω ∂P, ContinuousOn (fun t => F t ω) (Icc a b))
    (hCap : ∀ᵐ ω ∂P, ∀ t ∈ Icc a b, ‖F t ω‖ ≤ M)
    {S : ℕ → Ω → ℝ} {τ : Ω → ℝ}
    (hS : ∀ᵐ ω ∂P, ∀ k, S k ω ∈ Icc a b) (hτ : ∀ᵐ ω ∂P, τ ω ∈ Icc a b)
    (hStop : ∀ᵐ ω ∂P, Tendsto (fun k => S k ω) atTop (𝓝 (τ ω)))
    (hMeas : ∀ k, AEStronglyMeasurable (fun ω => F (S k ω) ω) P)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hE : ∀ k, (∫ ω, F (S k ω) ω ∂P) ≤ Real.exp (K*(b-a)) * (C + e k)) :
    (∫ ω, F (τ ω) ω ∂P) ≤ Real.exp (K*(b-a)) * C := by
  have hF : ∀ᵐ ω ∂P, Tendsto (fun k => F (S k ω) ω) atTop (𝓝 (F (τ ω) ω)) := by
    filter_upwards [hCont,hS,hτ,hStop] with ω hc hs ht hstop
    exact (hc (τ ω) ht).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hstop, Eventually.of_forall hs⟩)
  have hB (k : ℕ) : ∀ᵐ ω ∂P, ‖F (S k ω) ω‖ ≤ M := by
    filter_upwards [hS,hCap] with ω hs hb
    exact hb _ (hs k)
  have hU := tendsto_integral_of_dominated_convergence (fun _ : Ω => M)
    hMeas (integrable_const _) hB hF
  have hR : Tendsto (fun k => Real.exp (K*(b-a)) * (C + e k)) atTop
      (𝓝 (Real.exp (K*(b-a)) * C)) := by
    simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add he)
  exact le_of_tendsto_of_tendsto' hU hR hE

end LevyProbe
