module

public import Gaussian.ShortRangeResidualTailBounds
import Mathlib.Tactic.Positivity

/-! Counting bounds on both exterior Itô terms. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

/-- The normalized exterior terms retain the product of two small
amplitudes. In particular their bounds do not grow with the rank count. -/
theorem shortRange_scaled_exterior_ito_masses_le {ι : Type*} [Fintype ι] [DecidableEq ι] (core : Finset ι)
    (v g hess : ι → ℝ) {scale V G H : ℝ} (hScale : 0 ≤ scale)
    (hCount : scale * (Fintype.card ι : ℝ) ≤ 1)
    (hV₀ : 0 ≤ V) (hG₀ : 0 ≤ G) (hH₀ : 0 ≤ H)
    (hV : ∀ i ∉ core, |v i| ≤ V) (hG : ∀ i ∉ core, |g i| ≤ G)
    (hH : ∀ i ∉ core, |hess i| ≤ H) :
    scale * (∑ i ∈ Finset.univ \ core, |v i| * |hess i|) ≤ V * H ∧
    scale * (∑ i ∈ Finset.univ \ core, (g i)^2) ≤ G^2 := by
  have h := shortRange_scaled_exterior_residual_norms_le core v g (fun i => |hess i|) (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) hScale hCount (show (0:ℝ) ≤ 1 by norm_num)
    hV₀ hG₀ hH₀ (le_refl 0) (le_refl 0) (le_refl 0) hV hG hH
    (fun i _ => abs_nonneg (hess i)) (fun _ _ => le_refl 1) (fun _ _ => le_refl 0) (fun _ _ => le_refl 0)
    (fun _ _ => by rw [abs_zero])
  exact ⟨by simpa only [one_mul] using h.2.1, by simpa only [one_mul] using h.1⟩

end LevyProbe
