module

public import Gaussian.DysonPaddedWindowComparison
public import Gaussian.DysonPaddedGhostNoise

/-! High-probability padding error on the original common Brownian carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The only exceptional events in the original padding estimate are an
unbounded native window and a large ghost Brownian increment. All comparisons
hold simultaneously in native ranks and times on their common complement. -/
theorem measureReal_dysonPaddedWindow_sub_native_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (center : Fin (n+1)) {N outer gap radius noise rough : ℝ}
    (hN : 0 < N) (hRadius : 0 < radius) (hGap : 2*radius < gap) (hWide : gap ≤ 2*outer)
    (hNoise : 0 < noise) (hSmall : noise+T*(((n:ℝ)/N)*(gap-2*radius)⁻¹) < radius)
    (hOuter : rough+radius < outer)
    (d : Ω → Fin (n+1) → ℝ) (B : Ω → DysonWindowPath (2*n+1) T)
    {X : Ω → DysonWindowPath (n+1) T} {Y : Ω → DysonWindowPath (2*n+1) T}
    {W : Fin n → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsBrownianReal (W i) P) :
    let hT₀ := NNReal.coe_nonneg T
    let i := dysonPaddedRank center
    let j := dysonPaddedGhostRank center
    let B₁ (p : Ω) := shortRangeRankTimeProjection (ContinuousMap.id (Icc (0:ℝ) (T:ℝ))) i (B p)
    let B₂ (p : Ω) := shortRangeRankTimeProjection (ContinuousMap.id (Icc (0:ℝ) (T:ℝ))) j (B p)
    let error := T*(((2*n+1:ℕ):ℝ)/N)*(outer-(rough+radius))⁻¹
    (∀ᵐ p ∂P, AdditiveDriftWindowSolves hT₀ (dysonNativeNormalizedRepulsion N) (d p) (B₁ p) (X p) ∧
      AdditiveDriftWindowSolves hT₀ (dysonNativeNormalizedRepulsion N)
        (dysonPaddedStart center outer gap (d p)) (B p) (Y p) ∧
      (∀ t, StrictMono (X p t)) ∧ (∀ t, StrictMono (Y p t))) →
    (∀ᵐ p ∂P, ∀ t k, B₂ p t k = Real.sqrt (2/N)*W k t.val.toNNReal p) →
    P.real {p | ∃ t k, error < |Y p t (i k)-X p t k|} ≤
      P.real {p | ∃ t, rough < ‖X p t‖}+2*(n:ℝ)*Real.exp (-(noise^2*N/(4*(T:ℝ)))) := by
  intro hT₀ i j B₁ B₂ error hSol hB
  let bad : Set Ω := {p | ∃ t k, error < |Y p t (i k)-X p t k|}
  let badPos : Set Ω := {p | ∃ t, rough < ‖X p t‖}
  let badNoise : Set Ω := {p | ∃ t, noise < ‖B₂ p t-B₂ p ⟨0,left_mem_Icc.2 hT₀⟩‖}
  have hIncl : bad ≤ᵐ[P] badPos ∪ badNoise := by
    filter_upwards [hSol] with p hp
    rintro ⟨t,k,ht⟩
    by_contra! hn
    have hXPos : ∀ t, ‖X p t‖ ≤ rough := fun t =>
      le_of_not_gt fun h => hn (Or.inl ⟨t,h⟩)
    have hNoi : ∀ t, ‖B₂ p t-B₂ p ⟨0,left_mem_Icc.2 hT₀⟩‖ ≤ noise := fun t =>
      le_of_not_gt fun h => hn (Or.inr ⟨t,h⟩)
    have hEst := abs_dysonPaddedWindow_sub_native_le hT₀ center hN hRadius hGap hWide hSmall hOuter
      (d p) (B p) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hXPos hNoi t k
    exact (not_lt_of_ge hEst) ht
  have hExcess := measureReal_dysonPaddedGhostNoise_excess_le hT hN hNoise hW hB
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hIncl)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hExcess))

end LevyProbe
