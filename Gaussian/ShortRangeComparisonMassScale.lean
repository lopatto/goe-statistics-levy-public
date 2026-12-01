module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized block-mass scale in the actual short-range comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- Reduce the block-mass comparison to `N t₁/ℓ + (N t₁)^(-1)`.
Both discarded kernel tails use the larger observation clock. -/
theorem shortRangeComparison_block_mass_from_scale
    {x ell growth K initialRadius margin startTail observeTail rigidity mesh γ densityAge expU expPi endpoint : ℝ}
    (hx : 1 ≤ x) (hEll : 0 < ell) (hGrowth : 1 ≤ growth) (hK : 1 ≤ K)
    (hInitial : 0 < initialRadius) (hMargin : 0 < margin) (hγ : 0 < γ) (hMesh : 0 < mesh)
    (hRigid : 0 ≤ rigidity) (hAge : 0 ≤ densityAge) (hStart : 0 ≤ startTail) (hObserve : 0 ≤ observeTail)
    (_hExpU₀ : 0 ≤ expU) (_hExpPi₀ : 0 ≤ expPi)
    (hStartTail : startTail ≤ K*growth*x) (hObserveTail : observeTail ≤ K*growth*x)
    (hInitialScale : ell ≤ K*initialRadius) (hMarginScale : ell ≤ K*margin)
    (hRigidScale : rigidity/γ ≤ K*growth/x) (hMeshScale : mesh/γ ≤ K/x)
    (hAgeScale : densityAge/mesh ≤ K*x) (hExpU : expU ≤ K) (hExpPi : expPi ≤ K)
    (hEndpoint : endpoint ≤ K/x) :
    let Ctail := 2*K^2+4*K^3+2*K^2*(1+3*K*(1+K))
    let Cnear := 9*K^2*(1+K)+3*K^2+2*K
    observeTail*(2/margin) +
      ((9*expPi*(rigidity/γ))*(1+mesh/γ) +
        (mesh*(3*expPi/γ)+2*endpoint) +
        (2*densityAge*expU/mesh)*(2/margin)) +
      (1+expU*(3*(1+mesh/γ)))*(startTail*(2/initialRadius)) ≤
      ((Ctail+Cnear)*growth)*(x/ell+x⁻¹) := by
  intro Ctail Cnear
  have hx₀ := zero_lt_one.trans_le hx
  have hK₀ := zero_le_one.trans hK
  have hG₀ := zero_le_one.trans hGrowth
  have hFloor : mesh/γ ≤ K := hMeshScale.trans (div_le_self hK₀ hx)
  have hReciprocal (r : ℝ) (hr : 0 < r) (h : ell ≤ K*r) : 2/r ≤ 2*K/ell := by
    have q := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
    apply (div_le_div_iff₀ hr hEll).mpr
    linarith only [q]
  have hMarginInv := hReciprocal margin hMargin hMarginScale
  have hInitialInv := hReciprocal initialRadius hInitial hInitialScale
  have hTail (v r : ℝ) (hv : 0 ≤ v) (hr : 0 < r) (hV : v ≤ K*growth*x) (hR : 2/r ≤ 2*K/ell) :
      v*(2/r) ≤ 2*K^2*growth*(x/ell) := by
    refine (mul_le_mul hV hR (by positivity) (by positivity)).trans_eq ?_
    ring
  have h1 := hTail observeTail margin hObserve hMargin hObserveTail hMarginInv
  have h2 : (9*expPi*(rigidity/γ))*(1+mesh/γ) ≤ (9*K^2*(1+K))*growth*x⁻¹ := by
    calc
      _ ≤ (9*K*(K*growth/x))*(1+K) := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hExpPi (by norm_num)) hRigidScale (by positivity) (by positivity))
          (add_le_add (le_refl (1:ℝ)) hFloor) (by positivity) (by positivity)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have h3 : mesh*(3*expPi/γ)+2*endpoint ≤ (3*K^2+2*K)*growth*x⁻¹ := by
    have hm : mesh*(3*expPi/γ) ≤ 3*K^2/x := by
      calc
        _ = (3*expPi)*(mesh/γ) := by ring
        _ ≤ (3*K)*(K/x) := mul_le_mul (mul_le_mul_of_nonneg_left hExpPi (by norm_num))
          hMeshScale (by positivity) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ 3*K^2/x+2*(K/x) := add_le_add hm (mul_le_mul_of_nonneg_left hEndpoint (by norm_num))
      _ = ((3*K^2+2*K)*x⁻¹)*1 := by simp only [div_eq_mul_inv]; ring
      _ ≤ ((3*K^2+2*K)*x⁻¹)*growth := mul_le_mul_of_nonneg_left hGrowth (by positivity)
      _ = _ := by ring
  have h4 : (2*densityAge*expU/mesh)*(2/margin) ≤ (4*K^3)*growth*(x/ell) := by
    calc
      _ = ((2*expU)*(densityAge/mesh))*(2/margin) := by ring
      _ ≤ ((2*K)*(K*x))*(2*K/ell) := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hExpU (by norm_num)) hAgeScale (by positivity) (by positivity))
        hMarginInv (by positivity) (by positivity)
      _ = ((4*K^3)*(x/ell))*1 := by ring
      _ ≤ ((4*K^3)*(x/ell))*growth := mul_le_mul_of_nonneg_left hGrowth (by positivity)
      _ = _ := by ring
  have h5 : (1+expU*(3*(1+mesh/γ)))*(startTail*(2/initialRadius)) ≤
      (2*K^2*(1+3*K*(1+K)))*growth*(x/ell) := by
    calc
      _ ≤ (1+K*(3*(1+K)))*(2*K^2*growth*(x/ell)) := by
        apply mul_le_mul _ (hTail startTail initialRadius hStart hInitial hStartTail hInitialInv)
          (by positivity) (by positivity)
        exact add_le_add (le_refl (1:ℝ)) (mul_le_mul hExpU (mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (1:ℝ)) hFloor) (by norm_num)) (by positivity) hK₀)
      _ = _ := by ring
  have hSum := add_le_add (add_le_add h1 (add_le_add (add_le_add h2 h3) h4)) h5
  refine hSum.trans ?_
  have hCross₁ : 0 ≤ Ctail*growth*x⁻¹ := by unfold Ctail; positivity
  have hCross₂ : 0 ≤ Cnear*growth*(x/ell) := by unfold Cnear; positivity
  dsimp only [Cnear,Ctail] at hCross₁ hCross₂ ⊢
  linarith only [hCross₁,hCross₂]

end LevyProbe
