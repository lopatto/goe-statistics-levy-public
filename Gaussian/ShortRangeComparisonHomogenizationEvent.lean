module

public import Gaussian.ShortRangeComparisonAverageMeasurable
public import Gaussian.ShortRangeComparisonBlockGeometry
public import Gaussian.ShortRangeActualEndpointClock
import Mathlib.Tactic.Positivity

/-! One Borel event for all source ranks and every time in the original endpoint window. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace LevyProbe

/-- LSY (3.93) uses the same Borel event for every eligible source,
nearby observed rank, and endpoint time. The probability union is
over the finite rank sections of the long squared average. -/
theorem exists_shortRange_actual_homogenization_event_of_averages
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last) (hPath : Measurable path)
    (left right ell : ℕ) {scale : ℝ} (hScale : 0 ≤ scale)
    (sources : Finset (Fin n)) (origin mesh : ℝ) {density cutoff : ℝ≥0}
    (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {t₁ t₂ averageBound finalError : ℝ} (h₁ : 0 < t₁) (hLast : 2*t₁ ≤ last)
    {radius : ℕ} (hRadius : radius ≤ ell/10)
    (good : Set Ω) (hGood : MeasurableSet good) {ε₀ ε : ℝ≥0∞} (hGoodProb : P goodᶜ ≤ ε₀) :
    let U (ω : Ω) := shortRangeRatePathKernel (shortRangeParticleRatePath left right ell scale (path ω))
    let grid := flatParticleGrid (n := n) origin mesh
    let ζ (t : ℝ) (i j : Fin n) := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff
      (grid i-grid j)
    let avg (i j : Fin n) (ω : Ω) :=
      (∫ t in (t₁/2)..(2*t₁), (U ω 0 t i j-ζ t i j)^2)/(2*t₁-t₁/2)
    (∀ source ∈ sources, ∀ i : Fin n, Nat.dist i.val source.val ≤ ell/5 →
      P (good ∩ {ω | averageBound < avg i source ω}) ≤ ε) →
    (∀ ω ∈ good, ∀ source ∈ sources, ∀ row : Fin n, Nat.dist row.val source.val ≤ ell/10 →
      ∀ T ∈ Icc (t₁-t₂) (t₁+t₂),
        (∀ observer ∈ shortRangeIndexBlock row radius, avg observer source ω ≤ averageBound) →
        |U ω 0 T row source-ζ t₁ row source| ≤ finalError) →
    ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ good ∧ P Gᶜ ≤ ε₀+(n:ℝ≥0∞)^2*ε ∧
      ∀ ω ∈ G, ∀ source ∈ sources, ∀ row : Fin n, Nat.dist row.val source.val ≤ ell/10 →
        ∀ T ∈ Icc (t₁-t₂) (t₁+t₂), |U ω 0 T row source-ζ t₁ row source| ≤ finalError := by
  intro U grid ζ avg hSections hTransfer
  classical
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun k =>
    k.2 ∈ sources ∧ Nat.dist k.1.val k.2.val ≤ ell/5)
  have hMeas (k : Fin n × Fin n) (_ : k ∈ pairs) : Measurable (avg k.1 k.2) := by
    exact measurable_shortRange_cutoff_squared_average path hPath left right ell hScale k.1 k.2
      mesh (grid k.1-grid k.2) hDensity hCutoff (half_pos h₁) (by linarith only [h₁]) hLast
  have hSection (k : Fin n × Fin n) (hk : k ∈ pairs) :
      P (good ∩ {ω | averageBound < avg k.1 k.2 ω}) ≤ ε := by
    have h : k.2 ∈ sources ∧ Nat.dist k.1.val k.2.val ≤ ell/5 := (Finset.mem_filter.mp hk).2
    exact hSections k.2 h.1 k.1 h.2
  obtain ⟨G,hG,hSubset,hProb,hAvg⟩ := exists_shortRange_cutoff_all_averages_event P pairs
    (fun k => avg k.1 k.2) hMeas good hGood hGoodProb averageBound hSection
  have hCardNat : pairs.card ≤ n^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using Finset.card_le_univ pairs
  have hCard : (pairs.card:ℝ≥0∞) ≤ (n:ℝ≥0∞)^2 := by exact_mod_cast hCardNat
  refine ⟨G,hG,hSubset,hProb.trans (add_le_add le_rfl (mul_le_mul_left hCard ε)),?_⟩
  intro ω hω source hs row hRow T hT
  apply hTransfer ω (hSubset hω) source hs row hRow T hT
  intro observer hObs
  have hO : Nat.dist observer.val row.val ≤ radius := by
    rw [Nat.dist_comm]
    exact (Finset.mem_filter.mp hObs).2
  have hTriangle := Nat.dist.triangle_inequality observer.val row.val source.val
  have hSource : Nat.dist observer.val source.val ≤ ell/5 := by omega
  exact hAvg ω hω (observer,source) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hSource⟩)

end LevyProbe
