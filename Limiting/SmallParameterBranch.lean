module

public import Limiting.ResidualContraction

/-! One uniformly chosen neighborhood for the small-parameter branch
and its residual estimate. -/

@[expose] public section

open Metric Set

namespace LevyProbe

theorem exists_residual_branch_of_local_linearization {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (u : E ≃L[ℂ] E) (F : ℂ → E → E) (seed : E) (S : Set ℂ)
    {r₀ δ₀ A B : ℝ} (hr₀ : 0 < r₀) (hδ₀ : 0 < δ₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hApprox : ∀ z ∈ S, ‖z‖ ≤ δ₀ → ∀ x ∈ closedBall seed r₀, ∀ y ∈ closedBall seed r₀,
      ‖F z x-F z y-u (x-y)‖ ≤ A*(‖z‖+‖x-seed‖+‖y-seed‖)*‖x-y‖)
    (hAtSeed : ∀ z ∈ S, ‖z‖ ≤ δ₀ → ‖F z seed‖ ≤ B*‖z‖) :
    ∃ r > 0, r ≤ r₀ ∧ ∃ δ > 0, δ ≤ δ₀ ∧ ∃ Ω : ℂ → E,
      ∀ z ∈ S, ‖z‖ ≤ δ → Ω z ∈ closedBall seed r ∧ F z (Ω z) = 0 ∧
        ‖Ω z-seed‖ ≤ 2*‖u.symm.toContinuousLinearMap‖*B*‖z‖ ∧
        ∀ x ∈ closedBall seed r, ‖x-Ω z‖ ≤ 2*‖u.symm.toContinuousLinearMap‖*‖F z x‖ := by
  classical
  let K := ‖u.symm.toContinuousLinearMap‖
  let k := max 1 K
  let a := max 1 A
  let b := max 1 B
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left ..)
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left ..)
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left ..)
  have hKa : K*A ≤ k*a := mul_le_mul (le_max_right ..) (le_max_right ..) hA hk.le
  have hKb : K*B ≤ k*b := mul_le_mul (le_max_right ..) (le_max_right ..) hB hk.le
  let r := min r₀ (1/(12*k*a))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrr : r ≤ r₀ := min_le_left ..
  let δ := min δ₀ (min r (r/(2*k*b)))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hr (by positivity))
  have hδ₁ : δ ≤ δ₀ := min_le_left ..
  have hδ₂ : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ r/(2*k*b) := (min_le_right _ _).trans (min_le_right _ _)
  have hBall : closedBall seed r ⊆ closedBall seed r₀ :=
    fun _ hx => hx.trans hrr
  have hEx (z : ℂ) (hz : z ∈ S) (hZ : ‖z‖ ≤ δ) :
      ∃ y ∈ closedBall seed r, F z y = 0 ∧
        ∀ x ∈ closedBall seed r, ‖x-y‖ ≤ 2*K*‖F z x‖ := by
    have hZ₀ := hZ.trans hδ₁
    let e := A*(‖z‖+2*r)
    have hR (x : E) (hx : x ∈ closedBall seed r) (y : E) (hy : y ∈ closedBall seed r) :
        ‖F z x-F z y-u (x-y)‖ ≤ e*‖x-y‖ := by
      have hx' : ‖x-seed‖ ≤ r := by simpa [dist_eq_norm] using hx
      have hy' : ‖y-seed‖ ≤ r := by simpa [dist_eq_norm] using hy
      refine (hApprox z hz hZ₀ x (hBall hx) y (hBall hy)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    have hSmall : K*e ≤ 1/2 := by
      have hS : ‖z‖+2*r ≤ 3*r := by linarith [hZ.trans hδ₂]
      calc
        _ = (K*A)*(‖z‖+2*r) := by dsimp [e]; ring
        _ ≤ k*a*(3*r) := mul_le_mul hKa hS (by positivity) (by positivity)
        _ ≤ k*a*(3*(1/(12*k*a))) := by
          gcongr
          exact min_le_right ..
        _ = 1/4 := by field_simp; norm_num
        _ ≤ _ := by norm_num
    have hD : ‖u.symm (F z seed)‖ ≤ r/2 := by
      calc
        _ ≤ K*‖F z seed‖ := u.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ K*(B*‖z‖) := mul_le_mul_of_nonneg_left (hAtSeed z hz hZ₀) (norm_nonneg _)
        _ = (K*B)*‖z‖ := by ring
        _ ≤ k*b*(r/(2*k*b)) :=
          mul_le_mul hKb (hZ.trans hδ₃) (norm_nonneg _) (by positivity)
        _ = _ := by field_simp
    exact exists_residual_zero_and_error_bound u (F z) seed hr.le hR hSmall hD
  let Ω (z : ℂ) := if h : z ∈ S ∧ ‖z‖ ≤ δ then Classical.choose (hEx z h.1 h.2) else seed
  refine ⟨r,hr,hrr,δ,hδ,hδ₁,Ω,fun z hz hZ => ?_⟩
  have h := Classical.choose_spec (hEx z hz hZ)
  have hΩ : Ω z = Classical.choose (hEx z hz hZ) := by
    simp only [Ω,dite_eq_left (show z ∈ S ∧ ‖z‖ ≤ δ from ⟨hz,hZ⟩)]
  refine ⟨hΩ ▸ h.1,hΩ ▸ h.2.1,?_,fun x hx => hΩ ▸ h.2.2 x hx⟩
  rw [hΩ,norm_sub_rev]
  calc
    _ ≤ 2*K*‖F z seed‖ := h.2.2 seed (mem_closedBall_self hr.le)
    _ ≤ 2*K*(B*‖z‖) := mul_le_mul_of_nonneg_left (hAtSeed z hz (hZ.trans hδ₁)) (by positivity)
    _ = _ := by ring

end LevyProbe
