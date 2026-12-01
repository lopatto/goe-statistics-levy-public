module

public import Gaussian.ShortRangeCappedWindowFamily
public import Gaussian.AdditiveDriftAdaptedSignal

/-! Measurable shortened caps driven by an adapted, already integrated additive signal. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LevyProbe

/-- Composing the exact nested cap selectors with jointly measurable starts and
signals keeps all pathwise cap equations and makes every fixed-label prefix adapted. -/
theorem exists_shortRange_jointAdaptedCaps
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {n : ℕ} {T : ℝ≥0} (J : Fin (n+1) → Finset (Fin (n+1))) {N : ℝ} (hN : 0 < N)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) (hγM : Antitone γ)
    {z : Ω × A → Fin (n+1) → ℝ} {C : Ω × A → DysonWindowPath (n+1) T}
    (hz : Measurable z) (hC : Measurable C)
    (hz₀ : ∀ a : A, Measurable[ℱ 0] (fun ω => z (ω,a)))
    (hCPrefix : ∀ (a : A) (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun ω =>
      restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (C (ω,a)))) :
    ∃ (X : Ω × A → DysonWindowPath (n+1) T) (F : ℕ → Ω × A → DysonWindowPath (n+1) T),
      Measurable X ∧ (∀ k, Measurable (F k)) ∧
      (∀ k p, AdditiveDriftWindowSolves (NNReal.coe_nonneg T) (shortRangeCappedRepulsion J N (γ k))
        (z p) (C p) (F k p)) ∧
      (∀ p,
        Monotone (fun k => dysonWindowFirstHit (NNReal.coe_nonneg T) (dysonAdjacentGapBadSet n (γ k)) (F k p)) ∧
        (∀ {k l}, k ≤ l → EqOn (extendDysonWindowPath (NNReal.coe_nonneg T) (F k p))
          (extendDysonWindowPath (NNReal.coe_nonneg T) (F l p)) (Icc 0
            (dysonWindowFirstHit (NNReal.coe_nonneg T) (dysonAdjacentGapBadSet n (γ k)) (F k p)))) ∧
        ∀ k, dysonWindowFirstHit (NNReal.coe_nonneg T) (dysonAdjacentGapBadSet n (γ k)) (F k p) = T →
          X p = F k p ∧ AdditiveDriftWindowSolves (NNReal.coe_nonneg T)
          (shortRangeMaskedDysonRepulsion J N) (z p) (C p) (X p)) ∧
      ∀ (k : ℕ) (a : A) (r : ℝ≥0) (hr : r ≤ T), Measurable[ℱ r] (fun ω =>
        restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hr) (F k (ω,a))) := by
  obtain ⟨Y,G,hY,hG,hSol,hNested⟩ := exists_shortRangeCappedWindowFamily
    (NNReal.coe_nonneg T) J hN hγ hγM
  let input (p : Ω × A) := (z p,C p)
  have hM : Measurable input := hz.prodMk hC
  let X := Y ∘ input
  let F (k : ℕ) := G k ∘ input
  have hSol' (k : ℕ) (p : Ω × A) : AdditiveDriftWindowSolves (NNReal.coe_nonneg T)
      (shortRangeCappedRepulsion J N (γ k)) (z p) (C p) (F k p) := hSol k (input p)
  refine ⟨X,F,hY.comp hM,fun k => (hG k).comp hM,hSol',fun p => hNested (input p),?_⟩
  intro k a r hr
  have hLip := lipschitzWith_shortRangeCappedRepulsion J hN (hγ k)
  have hBound : ∀ y, ‖shortRangeCappedRepulsion J N (γ k) y‖ ≤
      (⟨N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*(γ k)⁻¹),by have h := hγ k; positivity⟩ : ℝ≥0) :=
    norm_shortRangeCappedRepulsion_le J hN (hγ k)
  exact AdditiveDriftWindowSolves.measurable_prefix_of_adapted_signal hLip hBound
    (fun ω => z (ω,a)) (fun ω => C (ω,a)) (fun ω => F k (ω,a)) (fun ω => hSol' k (ω,a))
    (hz₀ a) (hCPrefix a) r hr

end LevyProbe
