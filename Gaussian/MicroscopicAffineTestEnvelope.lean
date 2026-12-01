module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-! Uniform test-function control for bounded microscopic translations. -/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff Topology

namespace LevyProbe

/-- A compact smooth bump controls the effect of small changes to a
microscopic dilation and a bounded microscopic translation. -/
theorem exists_microscopicAffineTestEnvelope {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : Continuous F) (hFc : HasCompactSupport F) {M : ℝ} (hM : 0 ≤ M) :
    ∃ H : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ (∀ z, 0 ≤ H z) ∧
      ∀ ε > 0, ∃ η > 0, ∀ q d d' : ℝ, |q-1| < η → |d| ≤ M → |d'| ≤ M → |d-d'| < η →
        ∀ z, ‖F (fun i => q*z i+d)-F (fun i => z i+d')‖ ≤ ε*H z := by
  obtain ⟨R₀,hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin k → ℝ)).mp hFc.isBounded
  let R := max R₀ 1
  let U := R+M
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hU : 0 < U := add_pos_of_pos_of_nonneg hR hM
  let H : ContDiffBump (0 : Fin k → ℝ) := ⟨2*U,3*U,by positivity,by linarith only [hU]⟩
  refine ⟨H,H.contDiff,H.hasCompactSupport,H.nonneg',?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuous_iff.mp (hFc.uniformContinuous_of_continuous hF) ε hε
  let η := min (1/2:ℝ) (δ/(2*U+1))
  have hTwo : 0 < 2*U+1 := by positivity
  have hη : 0 < η := lt_min (by norm_num) (div_pos hδ hTwo)
  refine ⟨η,hη,?_⟩
  intro q d d' hq hd hd' hDist z
  have hq₁ : 1/2 < q := by linarith only [(abs_lt.mp (hq.trans_le (min_le_left _ _))).1]
  have hq₀ : 0 < q := (by norm_num : (0:ℝ) < 1/2).trans hq₁
  let T (x : ℝ) : Fin k → ℝ := fun _ => x
  have hT (x : ℝ) : ‖T x‖ ≤ |x| := (pi_norm_le_iff_of_nonneg (abs_nonneg x)).mpr
    (fun _ => (Real.norm_eq_abs x).le)
  have hZer (v : Fin k → ℝ) (hv : R < ‖v‖) : F v = 0 := by
    by_contra hn
    have hv₀ : ‖v‖ ≤ R₀ := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hR₀ (subset_closure hn)
    exact (not_lt_of_ge (hv₀.trans (le_max_left _ _))) hv
  change ‖F (q • z+T d)-F (z+T d')‖ ≤ ε*H z
  by_cases hz : ‖z‖ ≤ 2*U
  · have hH : H z = 1 := H.one_of_mem_closedBall
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
    have hAlgebra : q • z+T d-(z+T d') = (q-1) • z+T (d-d') := by
      rw [sub_smul,one_smul,show T (d-d') = T d-T d' by rfl]
      abel
    have hNear : dist (q • z+T d) (z+T d') < δ := by
      rw [dist_eq_norm,hAlgebra]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul,Real.norm_eq_abs]
      have hNear₁ : |q-1| * ‖z‖ ≤ η*(2*U) := mul_le_mul hq.le hz (norm_nonneg _) hη.le
      have hNear₂ : ‖T (d-d')‖ < η := (hT _).trans_lt hDist
      have hEta : η*(2*U+1) ≤ δ := (le_div_iff₀ hTwo).mp (min_le_right _ _)
      linarith only [hNear₁,hNear₂,hEta,mul_add η (2*U) 1,mul_one η]
    rw [hH,mul_one]
    simpa only [← dist_eq_norm] using (hMod hNear).le
  · have hz' : 2*U < ‖z‖ := lt_of_not_ge hz
    have hMoved : U < ‖q • z‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq₀]
      have h₀ := mul_lt_mul_of_pos_left hz' hq₀
      have h₁ := mul_lt_mul_of_pos_right hq₁ (show 0 < 2*U by positivity)
      linarith only [h₀,h₁]
    have hLower : ‖q • z‖ ≤ ‖q • z+T d‖+M := by
      have h := norm_sub_le (q • z+T d) (T d)
      rw [add_sub_cancel_right] at h
      exact h.trans (add_le_add le_rfl ((hT d).trans hd))
    have hLower' : ‖z‖ ≤ ‖z+T d'‖+M := by
      have h := norm_sub_le (z+T d') (T d')
      rw [add_sub_cancel_right] at h
      exact h.trans (add_le_add le_rfl ((hT d').trans hd'))
    have hLeft : F (q • z+T d) = 0 := hZer _ (by dsimp only [U] at hMoved; linarith only [hMoved,hLower])
    have hRight : F (z+T d') = 0 := hZer _ (by dsimp only [U] at hz'; linarith only [hz',hLower',hR,hM])
    rw [hLeft,hRight,sub_zero,norm_zero]
    exact mul_nonneg hε.le H.nonneg

end LevyProbe
