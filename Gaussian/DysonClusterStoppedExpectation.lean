module

public import Gaussian.ShortRangeGridExitLimit
public import Gaussian.DysonClusterGridExpectation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Lower expected bounds pass from the sampled exits to the first continuous exit. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- With open violations, the sampled first exits converge to the continuous
first exit. Uniform boundedness passes eventual lower expectation bounds to it. -/
theorem integrable_integral_dysonCluster_stopped_ge_of_grids
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {a b : ℝ} (hab : a ≤ b)
    (t : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hLeft : ∀ k, t k 0 = a) (hRight : ∀ k, t k (m k) = b)
    (hNested : ∀ k l, k ≤ l → ∀ j ≤ m k, ∃ i ≤ m l, t l i = t k j)
    (hDense : ∀ u ∈ Icc a b, ∀ δ > 0, ∃ k j, j ≤ m k ∧ dist (t k j) u < δ)
    (G : ℝ → Set Ω) (hG : ∀ t, MeasurableSet (G t))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s}) (F : ℝ → Ω → ℝ)
    (hM : ∀ s, Measurable (F s)) (hC : ∀ᵐ w ∂P, ContinuousOn (fun s => F s w) (Icc a b))
    {M : ℝ} (hB : ∀ s w, |F s w| ≤ M) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    let S (k : ℕ) (w : Ω) := t k (dysonGridStopIndex (fun j => w ∈ G (t k j)) (m k))
    let τ (w : Ω) := sInf ((Icc a b ∩ {s | w ∉ G s}) ∪ {b})
    (∀ᶠ k in atTop, (∫ w, F a w ∂P)-e k ≤ ∫ w, F (S k w) w ∂P) →
    Integrable (fun w => F (τ w) w) P ∧ (∫ w, F a w ∂P) ≤ ∫ w, F (τ w) w ∂P := by
  classical
  intro S τ hExpect
  have hS (k : ℕ) (w : Ω) : S k w ∈ Icc a b := by
    have he := dysonGridStopIndex_le (fun j => w ∈ G (t k j)) (m k)
    have h₁ := ht k (Nat.zero_le (dysonGridStopIndex (fun j => w ∈ G (t k j)) (m k)))
    have h₂ := ht k he
    exact ⟨hLeft k ▸ h₁,hRight k ▸ h₂⟩
  have hτ (w : Ω) : τ w ∈ Icc a b := by
    let A : Set ℝ := (Icc a b ∩ {s | w ∉ G s}) ∪ {b}
    have hb : b ∈ A := Or.inr rfl
    have hA : ∀ u ∈ A, a ≤ u := by
      rintro u (hu | hu)
      · exact hu.1.1
      · simpa only [mem_singleton_iff.mp hu] using hab
    exact ⟨le_csInf ⟨b,hb⟩ hA,csInf_le ⟨a,hA⟩ hb⟩
  have hSm (k : ℕ) : AEStronglyMeasurable (fun w => F (S k w) w) P := by
    have h := measurable_dysonGridStoppedValue (fun j => G (t k j)) (fun j => hG _) (m k) (m k)
      (fun j => F (t k j)) (fun j => hM _)
    refine h.aestronglyMeasurable.congr (ae_of_all _ fun w => ?_)
    change F (t k (min (m k) (dysonGridStopIndex (fun j => w ∈ G (t k j)) (m k)))) w = F (S k w) w
    rw [min_eq_right (dysonGridStopIndex_le _ _)]
  have hStop : ∀ᵐ w ∂P, Tendsto (fun k => F (S k w) w) atTop (𝓝 (F (τ w) w)) := by
    filter_upwards [hOpen,hC] with w hw hc
    have h := tendsto_dysonGridExit_of_isOpen hab hw t m ht hLeft hRight hNested hDense
    have hT : Tendsto (fun k => S k w) atTop (𝓝 (τ w)) := by simpa only [S,τ,mem_ofPred_eq,not_not] using h
    exact (hc _ (hτ w)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hT,Eventually.of_forall fun k => hS k w⟩)
  have hCap (k : ℕ) : ∀ᵐ w ∂P, ‖F (S k w) w‖ ≤ M := ae_of_all _ fun w => by
    rw [Real.norm_eq_abs]
    exact hB _ _
  have hStopInt : Integrable (fun w => F (τ w) w) P := Integrable.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop hSm hStop) M (ae_of_all P fun w => by
      rw [Real.norm_eq_abs]
      exact hB _ _)
  refine ⟨hStopInt,?_⟩
  have hR := tendsto_integral_of_dominated_convergence (fun _ : Ω => M) hSm (integrable_const _) hCap hStop
  have hL : Tendsto (fun k => (∫ w, F a w ∂P)-e k) atTop (𝓝 (∫ w, F a w ∂P)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub he
  exact le_of_tendsto_of_tendsto hL hR hExpect

end LevyProbe
