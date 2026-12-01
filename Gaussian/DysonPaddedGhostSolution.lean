module

public import Gaussian.DysonPaddedGhostConfinement
public import Gaussian.AdditiveDriftWindowMap

/-! A Borel realization of the distant ghost paths on their maximal-noise event. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal Interval

namespace LevyProbe

/-- An everywhere Borel capped map realizes the true native-normalized
ghost dynamics whenever the signal stays within its prescribed maximum.
The cap is inactive throughout every such window. -/
theorem exists_measurable_dysonPaddedGhostSolution {n : ℕ} {T N radius noise gap : ℝ}
    (hT : 0 ≤ T) (hN : 0 < N) (hRadius : 0 < radius) (hGap : 2*radius < gap)
    (hSmall : noise+T*(((n:ℝ)/N)*(gap-2*radius)⁻¹) < radius) :
    ∃ F : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T, Measurable F ∧
      ∀ p, (∀ i j, i < j → gap ≤ p.1 j-p.1 i) →
        (∀ t, ‖p.2 t-p.2 ⟨0,left_mem_Icc.2 hT⟩‖ ≤ noise) →
        AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) p.1 p.2 (F p) ∧
        ∀ t, StrictMono (F p t) ∧ ‖F p t-p.1‖ ≤ noise+T*(((n:ℝ)/N)*(gap-2*radius)⁻¹) := by
  let J (i : Fin n) := Finset.univ.erase i
  let g := gap-2*radius
  have hg : 0 < g := sub_pos.mpr hGap
  let K : ℝ≥0 := ⟨((n:ℝ)/N)*g⁻¹,by positivity⟩
  have hBound (x : Fin n → ℝ) : ‖shortRangeCappedRepulsion J N g x‖ ≤ K := by
    have hx := norm_shortRangeCappedRepulsion_le J hN hg x
    rw [Fintype.card_fin] at hx
    apply hx.trans_eq
    change N⁻¹*((n:ℝ)*g⁻¹) = ((n:ℝ)/N)*g⁻¹
    rw [div_eq_mul_inv]
    ring
  obtain ⟨F,hF,hCap⟩ := exists_lipschitz_additiveDriftWindowSolutionMap hT
    (lipschitzWith_shortRangeCappedRepulsion J hN hg) hBound
  refine ⟨F,hF.continuous.measurable,?_⟩
  intro p hInitial hNoise
  have hNear := (hCap p).norm_sub_initial_le_of_local_drift hT hRadius (NNReal.coe_nonneg K) hSmall
    hNoise (fun y _ => hBound y)
  have hSafe (t : Icc (0:ℝ) T) (i j : Fin n) (hij : i < j) : g ≤ F p t j-F p t i := by
    have hr := (hNear t).trans hSmall.le
    have hi := (abs_le.1 ((norm_le_pi_norm (F p t-p.1) i).trans hr)).2
    have hj := (abs_le.1 ((norm_le_pi_norm (F p t-p.1) j).trans hr)).1
    have h := hInitial i j hij
    change F p t i-p.1 i ≤ radius at hi
    change -radius ≤ F p t j-p.1 j at hj
    dsimp [g]
    linarith only [h,hi,hj]
  have hEq (t : Icc (0:ℝ) T) :
      shortRangeCappedRepulsion J N g (F p t) = dysonNativeNormalizedRepulsion N (F p t) := by
    funext i
    apply shortRangeCappedRepulsion_eq J N hg
    intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj).symm with h | h
    · rw [abs_sub_comm]
      exact (hSafe t i j h).trans (le_abs_self _)
    · exact (hSafe t j i h).trans (le_abs_self _)
  refine ⟨?_,fun t => ⟨fun i j h => sub_pos.1 (hg.trans_le (hSafe t i j h)),hNear t⟩⟩
  intro t
  have hc (u : ℝ) : shortRangeCappedRepulsion J N g (extendDysonWindowPath hT (F p) u) =
      dysonNativeNormalizedRepulsion N (extendDysonWindowPath hT (F p) u) :=
    hEq (projIcc 0 T hT u)
  have ht := hCap p t
  simp_rw [hc] at ht
  exact ht

end LevyProbe
