module

public import Gaussian.DysonClusterBarrierVanishing
public import Mathlib.MeasureTheory.Measure.Continuity

/-! Uniform cluster crossing bounds pass through the nested compatible capped paths. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- A downward crossing before all safety conditions and a cap exit is
preserved by every finer cap. Its outer measure keeps the per-cap bound. -/
theorem measure_dysonCluster_radiusCrossings_nested_le {Ω V : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s t ℓ : ℝ} (hs : 0 ≤ s) {b : ℝ≥0∞} (A : Set Ω)
    (x : ℕ → ℝ → Ω → V) (τ : ℕ → Ω → ℝ) (r : V → ℝ) (G : ℝ → Ω → V → Prop)
    (hτ : ∀ w, Monotone (fun k => τ k w))
    (hEq : ∀ {k l : ℕ}, k ≤ l → ∀ w, EqOn (fun u => x k u w) (fun u => x l u w) (Icc 0 (τ k w)))
    (hP : ∀ k, P {w | w ∈ A ∧ ∃ u ∈ Icc s t, r (x k u w) < ℓ ∧
      ∀ v ∈ Icc s u, v ≤ τ k w ∧ G v w (x k v w)} ≤ b) :
    P {w | ∃ k, w ∈ A ∧ ∃ u ∈ Icc s t, r (x k u w) < ℓ ∧
      ∀ v ∈ Icc s u, v ≤ τ k w ∧ G v w (x k v w)} ≤ b := by
  let E (k : ℕ) : Set Ω := {w | w ∈ A ∧ ∃ u ∈ Icc s t, r (x k u w) < ℓ ∧
    ∀ v ∈ Icc s u, v ≤ τ k w ∧ G v w (x k v w)}
  have hMono : Monotone E := by
    intro k l hkl w hw
    obtain ⟨hA,u,hu,hr,hG⟩ := hw
    have huEq : x k u w = x l u w := hEq hkl w ⟨hs.trans hu.1,(hG u ⟨hu.1,le_rfl⟩).1⟩
    refine ⟨hA,u,hu,?_,?_⟩
    · rwa [← huEq]
    intro v hv
    obtain ⟨hvt,hvg⟩ := hG v hv
    have he : x k v w = x l v w := hEq hkl w ⟨hs.trans hv.1,hvt⟩
    exact ⟨hvt.trans (hτ w hkl),by rwa [← he]⟩
  have he : {w | ∃ k, w ∈ A ∧ ∃ u ∈ Icc s t, r (x k u w) < ℓ ∧
      ∀ v ∈ Icc s u, v ≤ τ k w ∧ G v w (x k v w)} = ⋃ k, E k := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,E]
  rw [he,hMono.measure_iUnion]
  exact iSup_le hP

/-- A collision event that eventually crosses every lower level before the
other safe conditions fails with probability zero, using only one uniform
logarithmic crossing budget for all the caps. -/
theorem measure_eq_zero_of_dysonCluster_nestedCrossings {Ω V : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s t d c M C : ℝ} (hs : 0 ≤ s)
    (hd : 0 < d) (hc : 0 ≤ c) (hC : 0 ≤ C) (A H : Set Ω)
    (x : ℕ → ℝ → Ω → V) (τ : ℕ → Ω → ℝ) (r : V → ℝ) (G : ℝ → Ω → V → Prop)
    (hτ : ∀ w, Monotone (fun k => τ k w))
    (hEq : ∀ {k l : ℕ}, k ≤ l → ∀ w, EqOn (fun u => x k u w) (fun u => x l u w) (Icc 0 (τ k w)))
    (hH : ∀ a ∈ Ioo 0 d, ∀ᵐ w ∂P, w ∈ H → ∃ k,
      w ∈ A ∧ ∃ u ∈ Icc s t, r (x k u w) < a ∧ ∀ v ∈ Icc s u, v ≤ τ k w ∧ G v w (x k v w))
    (hP : ∀ a ∈ Ioo 0 d, dysonClusterLogSqrt c a < M → ∀ k,
      P {w | w ∈ A ∧ ∃ u ∈ Icc s t, r (x k u w) < a ∧
        ∀ v ∈ Icc s u, v ≤ τ k w ∧ G v w (x k v w)} ≤
          ENNReal.ofReal (C/(M-dysonClusterLogSqrt c a))) : P H = 0 := by
  apply measure_eq_zero_of_dysonCluster_barrier H hd hc hC
  intro a ha hM
  have hDom : H ≤ᵐ[P] {w | ∃ k, w ∈ A ∧ ∃ u ∈ Icc s t, r (x k u w) < a ∧
      ∀ v ∈ Icc s u, v ≤ τ k w ∧ G v w (x k v w)} := hH a ha
  exact (measure_mono_ae hDom).trans
    (measure_dysonCluster_radiusCrossings_nested_le hs A x τ r G hτ hEq (hP a ha hM))

end LevyProbe
