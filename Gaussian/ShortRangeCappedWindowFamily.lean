module

public import Gaussian.AdditiveDriftWindowUncap
public import Gaussian.DysonWindowGapExit
public import Gaussian.ShortRangeMaskedRepulsion

/-! The masked reciprocal Dyson drift has a consistent measurable family of adjacent-gap caps. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The exact reciprocal drift for any fixed finite neighbor mask. -/
def shortRangeMaskedDysonRepulsion {ι : Type*} (J : ι → Finset ι) (N : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  N⁻¹ * ∑ j ∈ J i, (x i-x j)⁻¹

/-- Off the adjacent-gap bad set every masked interaction has its exact reciprocal value. -/
theorem shortRangeCappedRepulsion_eq_masked_of_safe {n : ℕ} (J : Fin (n+1) → Finset (Fin (n+1)))
    (N : ℝ) {γ : ℝ} (hγ : 0 < γ) {x : Fin (n+1) → ℝ} (hx : x ∉ dysonAdjacentGapBadSet n γ) :
    shortRangeCappedRepulsion J N γ x = shortRangeMaskedDysonRepulsion J N x := by
  funext i
  unfold shortRangeCappedRepulsion shortRangeMaskedDysonRepulsion
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i=j
  · subst j
    simp [shortRangeCappedReciprocal]
  · exact shortRangeCappedReciprocal_eq_inv hγ (dysonAdjacentGap_abs_pair_of_not_mem_badSet hγ hx h)

/-- The exact finite masked Dyson caps form a measurable nested family with adjacent-gap
exit times. On every input where a cap survives the whole horizon, the measurable common
path satisfies the original masked reciprocal equation. -/
theorem exists_shortRangeCappedWindowFamily {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin (n+1) → Finset (Fin (n+1))) {N : ℝ} (hN : 0 < N) {γ : ℕ → ℝ}
    (hγ : ∀ k, 0 < γ k) (hγMono : Antitone γ) :
    let P := (Fin (n+1) → ℝ) × DysonWindowPath (n+1) T
    ∃ (X : P → DysonWindowPath (n+1) T) (F : ℕ → P → DysonWindowPath (n+1) T),
      Measurable X ∧ (∀ k, Measurable (F k)) ∧
      (∀ k p, AdditiveDriftWindowSolves hT (shortRangeCappedRepulsion J N (γ k)) p.1 p.2 (F k p)) ∧
      ∀ p, Monotone (fun k => dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (F k p)) ∧
        (∀ {k l}, k ≤ l →
          EqOn (extendDysonWindowPath hT (F k p)) (extendDysonWindowPath hT (F l p))
            (Icc 0 (dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (F k p)))) ∧
        ∀ k, dysonWindowFirstHit hT (dysonAdjacentGapBadSet n (γ k)) (F k p) = T →
          X p = F k p ∧ AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) p.1 p.2 (X p) := by
  intro P
  let R := shortRangeMaskedDysonRepulsion J N
  let Rcap (k : ℕ) := shortRangeCappedRepulsion J N (γ k)
  let A (k : ℕ) := dysonAdjacentGapBadSet n (γ k)
  have hA (k : ℕ) : IsClosed (A k) := isClosed_dysonAdjacentGapBadSet n (γ k)
  have hD (k : ℕ) : ∃ K L : ℝ≥0, LipschitzWith K (Rcap k) ∧ ∀ x, ‖Rcap k x‖ ≤ L := by
    refine ⟨_,⟨N⁻¹*((Fintype.card (Fin (n+1)):ℝ)*(γ k)⁻¹),by have h := hγ k; positivity⟩,
      lipschitzWith_shortRangeCappedRepulsion J hN (hγ k),?_⟩
    exact norm_shortRangeCappedRepulsion_le J hN (hγ k)
  have hSafe (k : ℕ) (x : Fin (n+1) → ℝ) (hx : x ∉ A k) : Rcap k x = R x :=
    shortRangeCappedRepulsion_eq_masked_of_safe J N (hγ k) hx
  have hAM : Antitone A := (monotone_dysonAdjacentGapBadSet n).comp_antitone hγMono
  have hSame {k l : ℕ} (hkl : k ≤ l) (x : Fin (n+1) → ℝ) (hx : x ∉ A k) :
      Rcap k x = Rcap l x :=
    (hSafe k x hx).trans (hSafe l x (fun h => hx (hAM hkl h))).symm
  obtain ⟨F,hF,hSol,hNested⟩ := exists_nested_additiveDriftWindowSolutions hT Rcap A hD hA hAM hSame
  obtain ⟨X,hX,hUncap⟩ := exists_measurable_additiveDriftWindow_uncapped_of_nested hT R hA hF hSol
    hSafe (by intro p k l hkl; exact (hNested p).2 hkl)
  refine ⟨X,F,hX,hF,hSol,?_⟩
  intro p
  exact ⟨(hNested p).1,(hNested p).2,hUncap p⟩

end LevyProbe
