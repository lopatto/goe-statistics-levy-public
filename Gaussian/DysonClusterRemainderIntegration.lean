module

public import Gaussian.DysonClusterRemainderMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating the cluster step-error envelope gives the Brownian mesh decay. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace LevyProbe

def dysonClusterStepErrorEnvelope (p d : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 3 6, p^(k:ℕ)) + (d*p+d*p^2)

theorem integral_dysonClusterStepErrorEnvelope_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (p d : Ω → ℝ) {u C K : ℝ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hp₀ : ∀ᵐ w ∂P, 0 ≤ p w) (hd₀ : ∀ᵐ w ∂P, 0 ≤ d w ∧ d w ≤ K*u^2)
    (hdM : AEMeasurable d P)
    (hMom : ∀ k : ℕ, k ≤ 6 → Integrable (fun w => p w^k) P ∧
      (∫ w, p w^k ∂P) ≤ C*u^k) :
    Integrable (fun w => dysonClusterStepErrorEnvelope (p w) (d w)) P ∧
      (∫ w, dysonClusterStepErrorEnvelope (p w) (d w) ∂P) ≤ (4+2*K)*C*u^3 := by
  have hDp (k : ℕ) (hk : 1 ≤ k) (hk₆ : k ≤ 6) :=
    integral_cluster_drift_mul_increment_pow_le p d hu hu₁ hC hK hp₀ hd₀ hdM hk
      (hMom k hk₆).1 (hMom k hk₆).2
  have hDp₁ : Integrable (fun w => d w*p w) P ∧ (∫ w, d w*p w ∂P) ≤ K*C*u^3 := by
    simpa only [pow_one] using hDp 1 le_rfl (by omega)
  have hDp₂ := hDp 2 (by omega) (by omega)
  have hInt (k : ℕ) (hk : k ∈ Finset.Icc 3 6) : Integrable (fun w => p w^k) P :=
    (hMom k (Finset.mem_Icc.mp hk).2).1
  have hPure : Integrable (fun w => ∑ k ∈ Finset.Icc (3:ℕ) 6, p w^k) P :=
    integrable_finsetSum _ hInt
  have hIpure : (∫ w, ∑ k ∈ Finset.Icc (3:ℕ) 6, p w^k ∂P) ≤ 4*(C*u^3) := by
    rw [integral_finsetSum _ hInt]
    calc
      _ ≤ ∑ _k ∈ Finset.Icc (3:ℕ) 6, C*u^3 := Finset.sum_le_sum fun k hk =>
        integral_cluster_increment_high_power_le hu hu₁ hC p (Finset.mem_Icc.mp hk).1
          (hMom k (Finset.mem_Icc.mp hk).2).2
      _ = _ := by simp [Nat.card_Icc]
  have hVar : Integrable (fun w => d w*p w+d w*p w^2) P := hDp₁.1.add hDp₂.1
  refine ⟨hPure.add hVar,?_⟩
  unfold dysonClusterStepErrorEnvelope
  rw [integral_add hPure hVar,integral_add hDp₁.1 hDp₂.1]
  exact (add_le_add hIpure (add_le_add hDp₁.2 hDp₂.2)).trans_eq (by ring)

end LevyProbe
