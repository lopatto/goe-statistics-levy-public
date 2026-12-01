module

public import Gaussian.DysonPaddedBlockDrift
public import Gaussian.DysonWindowClosedExit

/-! The distant auxiliary particles stay near their starts on the Brownian maximal event. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace LevyProbe

/-- A local drift bound on a closed displacement ball and a small signal
increment bound prevent exit throughout the compact time window. -/
theorem AdditiveDriftWindowSolves.norm_sub_initial_le_of_local_drift {n : ℕ}
    {T : ℝ} (hT : 0 ≤ T) {R : (Fin n → ℝ) → Fin n → ℝ}
    {d : Fin n → ℝ} {B X : DysonWindowPath n T} (hX : AdditiveDriftWindowSolves hT R d B X)
    {radius noise rate : ℝ} (hRadius : 0 < radius) (hRate : 0 ≤ rate)
    (hSmall : noise+T*rate < radius)
    (hNoise : ∀ t, ‖B t-B ⟨0,left_mem_Icc.2 hT⟩‖ ≤ noise)
    (hBound : ∀ y, ‖y-d‖ ≤ radius → ‖R y‖ ≤ rate) :
    ∀ t, ‖X t-d‖ ≤ noise+T*rate := by
  let A : Set (Fin n → ℝ) := {y | radius ≤ ‖y-d‖}
  have hA : IsClosed A := isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  let τ := dysonWindowFirstHit hT A X
  have hτ : τ ∈ Icc (0:ℝ) T := dysonWindowFirstHit_mem_Icc hT hA X
  let Z := extendDysonWindowPath hT X
  have hNear (s : ℝ) (hs : s ∈ Icc 0 τ) : ‖Z s-d‖ ≤ radius := by
    by_cases hz : τ = 0
    · have hs' : s = 0 := le_antisymm (hs.2.trans_eq hz) hs.1
      subst s
      rw [show Z 0 = X ⟨0,left_mem_Icc.2 hT⟩ from extendDysonWindowPath_of_mem hT X (left_mem_Icc.2 hT),
        hX.initial,sub_self,norm_zero]
      exact hRadius.le
    · let S : Set ℝ := {u | ‖Z u-d‖ ≤ radius}
      have hClosed : IsClosed S := isClosed_le ((continuous_extendDysonWindowPath hT X).sub continuous_const).norm
        continuous_const
      have hSubset : Ico (0:ℝ) τ ⊆ S := by
        intro v hv
        change ‖Z v-d‖ ≤ radius
        have hv' : ¬radius ≤ ‖Z v-d‖ :=
          dysonWindowFirstHit_state_not_mem_before hT hA X hv.1 hv.2
        exact (lt_of_not_ge hv').le
      have hFin := closure_mono hSubset
      rw [closure_Ico (Ne.symm hz),hClosed.closure_eq] at hFin
      exact hFin hs
  have hEst (s : Icc (0:ℝ) T) (hs : s.val ≤ τ) : ‖X s-d‖ ≤ noise+T*rate := by
    have hInt : ‖∫ v in (0:ℝ)..s.val, R (Z v)‖ ≤ rate*|s.val-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro v hv
      rw [uIoc_of_le s.property.1] at hv
      exact hBound _ (hNear v ⟨hv.1.le,hv.2.trans hs⟩)
    rw [sub_zero,abs_of_nonneg s.property.1] at hInt
    have he : X s-d = (B s-B ⟨0,left_mem_Icc.2 hT⟩) +
        ∫ v in (0:ℝ)..s.val, R (Z v) := by
      rw [hX s]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (hNoise s)
      (hInt.trans ((mul_le_mul_of_nonneg_left s.property.2 hRate).trans_eq (mul_comm _ _))))
  have hEnd : τ = T := by
    apply le_antisymm hτ.2
    by_contra! ht
    have hHit : radius ≤ ‖Z τ-d‖ := dysonWindowFirstHit_state_mem_of_lt hT hA X ht
    rw [show Z τ = X ⟨τ,hτ⟩ from extendDysonWindowPath_of_mem hT X hτ] at hHit
    exact (not_lt_of_ge hHit) ((hEst ⟨τ,hτ⟩ le_rfl).trans_lt hSmall)
  intro t
  exact hEst t (t.property.2.trans_eq hEnd.symm)

private theorem abs_gap_lower_of_sup_near {n : ℕ} {x y : Fin n → ℝ} {gap radius : ℝ}
    (hNear : ‖y-x‖ ≤ radius) {i j : Fin n} (hGap : gap ≤ |x i-x j|) :
    gap-2*radius ≤ |y i-y j| := by
  have hi : |(y-x) i| ≤ radius := (norm_le_pi_norm (y-x) i).trans hNear
  have hj : |(y-x) j| ≤ radius := (norm_le_pi_norm (y-x) j).trans hNear
  have he : x i-x j = (y i-y j)-((y-x) i-(y-x) j) := by simp only [Pi.sub_apply]; ring
  have h₁ : |x i-x j| ≤ |y i-y j|+|(y-x) i-(y-x) j| := by
    rw [he]
    exact abs_sub _ _
  have h₂ : |(y-x) i-(y-x) j| ≤ radius+radius := (abs_sub _ _).trans (add_le_add hi hj)
  have h := hGap.trans (h₁.trans (add_le_add le_rfl h₂))
  linarith only [h]

/-- LSY (C.10) on the scalar Brownian maximal event. Large ghost separation
keeps all reciprocal forces small up to the first possible displacement exit. -/
theorem norm_dysonPaddedGhostPath_sub_initial_le {n : ℕ}
    {T N radius noise gap : ℝ} (hT : 0 ≤ T) (hN : 0 < N) (hRadius : 0 < radius)
    (hGap : 2*radius < gap) (hSmall : noise+T*(((n:ℝ)/N)*(gap-2*radius)⁻¹) < radius)
    {d : Fin n → ℝ} {B X : DysonWindowPath n T}
    (hX : AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) d B X)
    (hInitial : ∀ i j, j ≠ i → gap ≤ |d i-d j|)
    (hNoise : ∀ t, ‖B t-B ⟨0,left_mem_Icc.2 hT⟩‖ ≤ noise) :
    ∀ t, ‖X t-d‖ ≤ noise+T*(((n:ℝ)/N)*(gap-2*radius)⁻¹) := by
  have hSep : 0 < gap-2*radius := sub_pos.mpr hGap
  refine hX.norm_sub_initial_le_of_local_drift hT hRadius (by positivity) hSmall hNoise ?_
  intro y hy
  rw [← shortRangeMaskedDysonRepulsion_full_eq_native N y]
  exact norm_shortRangeMaskedDysonRepulsion_le_of_gap (fun _ => Finset.univ) hN.le hSep
    (fun i j _ h => abs_gap_lower_of_sup_near hy (hInitial i j h))

end LevyProbe
