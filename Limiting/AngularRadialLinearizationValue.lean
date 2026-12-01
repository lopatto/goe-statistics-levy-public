module

public import Limiting.AngularRadialLayer
public import Limiting.DampedMomentLinearRegularity
import Mathlib.Analysis.Calculus.MeanValue

/-! The radial difference is close to its linearization at the constant zero-height seed. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

/-- The radial derivative at zero height is the derivative of the reciprocal. -/
theorem mul_dampedMomentIntegral_seed {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) :
    (β:ℂ) * dampedMomentIntegral β (2*β) 0 (q:ℂ) = ((q:ℂ)^2)⁻¹ := by
  let c : ℂ := q
  have hcr : 0 < c.re := by simpa only [c,Complex.ofReal_re] using hq
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hNear : {w : ℂ | 0 < w.re} ∈ 𝓝 c := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hcr
  have hEq : (fun w : ℂ => angularRadialLayer β w 0) =ᶠ[𝓝 c] (fun w => w⁻¹) := by
    filter_upwards [hNear] with w hw
    exact angularRadialLayer_zero hβ hw
  have h₁ := hasDerivAt_angularRadialLayer_fractional hβ hcr (B := (0:ℂ)) (by simp)
  have h₂ := (hasDerivAt_inv hc).congr_of_eventuallyEq hEq
  have h := h₁.unique h₂
  exact neg_injective (by simpa only [neg_mul] using h)

/-- Positive fractional damping controls changes in either damping coefficient. -/
theorem exists_norm_dampedMomentIntegral_sub_seed_le {β t a q : ℝ}
    (hβ : 0 < β) (ht : 0 < t) (ha : 0 < a) (hq : a ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {B u : ℂ}, 0 ≤ B.re → a ≤ u.re →
      ‖dampedMomentIntegral β t B u-dampedMomentIntegral β t 0 (q:ℂ)‖ ≤
        K*(‖B‖+‖u-(q:ℂ)‖) := by
  let A := ∫ x in Ioi (0:ℝ), x^t*Real.exp (-(a*x^β))
  let D := ∫ x in Ioi (0:ℝ), x^(t+β-1)*Real.exp (-(a*x^β))
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_pos _).le
  have hD : 0 ≤ D := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hx).le _) (Real.exp_pos _).le
  refine ⟨max A D, hA.trans (le_max_left _ _), ?_⟩
  intro B u hB hu
  have h₁ : ‖dampedMomentIntegral β t B u-dampedMomentIntegral β t 0 u‖ ≤ A*‖B‖ := by
    simpa only [sub_zero] using norm_dampedMomentIntegral_sub_linear_le hβ ht ha
      hB (show 0 ≤ (0:ℂ).re by simp) hu
  have h₂ : ‖dampedMomentIntegral β t 0 u-dampedMomentIntegral β t 0 (q:ℂ)‖ ≤ D*‖u-(q:ℂ)‖ :=
    norm_dampedMomentIntegral_sub_le hβ ht ha (by simp) hu (by simpa only [Complex.ofReal_re] using hq)
  calc
    _ ≤ ‖dampedMomentIntegral β t B u-dampedMomentIntegral β t 0 u‖ +
        ‖dampedMomentIntegral β t 0 u-dampedMomentIntegral β t 0 (q:ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A*‖B‖+D*‖u-(q:ℂ)‖ := add_le_add h₁ h₂
    _ ≤ max A D*‖B‖+max A D*‖u-(q:ℂ)‖ := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = _ := (mul_add _ _ _).symm

/-- The two-point value error relative to the radial linearization is the
distance between the inputs times their distances from the seed and zero height. -/
theorem exists_norm_angularRadialLayer_linearization_sub_le {β a q : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hq : a ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {B u v : ℂ}, 0 ≤ B.re → a ≤ u.re → a ≤ v.re →
      ‖angularRadialLayer β u B-angularRadialLayer β v B+((q:ℂ)^2)⁻¹*(u-v)‖ ≤
        K*(‖B‖+‖u-(q:ℂ)‖+‖v-(q:ℂ)‖)*‖u-v‖ := by
  obtain ⟨K,hK,hMoment⟩ := exists_norm_dampedMomentIntegral_sub_seed_le hβ (by positivity : 0 < 2*β) ha hq
  have hSeed := mul_dampedMomentIntegral_seed hβ (ha.trans_le hq)
  refine ⟨β*K,mul_nonneg hβ.le hK,?_⟩
  intro B u v hB hu hv
  let c : ℂ := q
  let D := ‖u-c‖+‖v-c‖
  have hD : 0 ≤ D := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let S := {w : ℂ | a ≤ w.re} ∩ Metric.closedBall c D
  have hS : Convex ℝ S :=
    (convex_halfSpace_ge (Complex.reCLM : ℂ →ₗ[ℝ] ℝ).isLinear a).inter (convex_closedBall c D)
  have huv : u ∈ S := ⟨hu, by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact le_add_of_nonneg_right (norm_nonneg _)⟩
  have hvv : v ∈ S := ⟨hv, by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact le_add_of_nonneg_left (norm_nonneg _)⟩
  let f (w : ℂ) := angularRadialLayer β w B+(c^2)⁻¹*w
  let df (w : ℂ) := (β:ℂ)*(dampedMomentIntegral β (2*β) 0 c-dampedMomentIntegral β (2*β) B w)
  have hDer (w : ℂ) (hw : w ∈ S) : HasDerivWithinAt f (df w) S w := by
    have h := (hasDerivAt_angularRadialLayer_fractional hβ (ha.trans_le hw.1) hB).add
      ((hasDerivAt_id w).const_mul (c^2)⁻¹)
    apply (h.congr_deriv ?_).hasDerivWithinAt
    change -(β:ℂ)*dampedMomentIntegral β (2*β) B w+(c^2)⁻¹*1 = df w
    unfold df
    rw [mul_one,← hSeed]
    ring
  have hBound (w : ℂ) (hw : w ∈ S) : ‖df w‖ ≤ (β*K)*(‖B‖+D) := by
    have hClose := hw.2
    rw [Metric.mem_closedBall,dist_eq_norm] at hClose
    unfold df
    rw [norm_mul,Complex.norm_of_nonneg hβ.le,norm_sub_rev]
    calc
      _ ≤ β*(K*(‖B‖+‖w-c‖)) := mul_le_mul_of_nonneg_left (hMoment hB hw.1) hβ.le
      _ ≤ β*(K*(‖B‖+D)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hClose) hK) hβ.le
      _ = _ := by ring
  have hMain := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hDer hBound hvv huv
  have hEq : f u-f v = angularRadialLayer β u B-angularRadialLayer β v B+((q:ℂ)^2)⁻¹*(u-v) := by
    unfold f c
    ring
  rwa [hEq,show ‖B‖+D = ‖B‖+‖u-(q:ℂ)‖+‖v-(q:ℂ)‖ by unfold D c; ring] at hMain

end LevyProbe
