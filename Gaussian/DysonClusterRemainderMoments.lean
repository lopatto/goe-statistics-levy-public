module

public import Gaussian.DysonClusterDriftMoments
import Mathlib.Tactic.Positivity

/-! Every monomial in the cluster remainder has expected order at least three halves of a mesh step. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

private theorem pow_le_cube_of_le_one {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    {k : ℕ} (hk : 3 ≤ k) : u^k ≤ u^3 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hu _) (pow_le_one₀ hu hu₁)

theorem integral_cluster_increment_high_power_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u C : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hC : 0 ≤ C)
    (p : Ω → ℝ) {k : ℕ} (hk : 3 ≤ k)
    (hE : (∫ w, p w^k ∂P) ≤ C*u^k) :
    (∫ w, p w^k ∂P) ≤ C*u^3 :=
  hE.trans (mul_le_mul_of_nonneg_left (pow_le_cube_of_le_one hu hu₁ hk) hC)

theorem integral_cluster_drift_mul_increment_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (p d : Ω → ℝ) {u C K : ℝ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hp₀ : ∀ᵐ w ∂P, 0 ≤ p w) (hd₀ : ∀ᵐ w ∂P, 0 ≤ d w ∧ d w ≤ K*u^2)
    (hdM : AEMeasurable d P) {k : ℕ} (hk : 1 ≤ k)
    (hI : Integrable (fun w => p w^k) P) (hE : (∫ w, p w^k ∂P) ≤ C*u^k) :
    Integrable (fun w => d w*(p w)^k) P ∧
      (∫ w, d w*(p w)^k ∂P) ≤ K*C*u^3 := by
  have hd : ∀ᵐ w ∂P, |d w*(p w)^k| ≤ (K*u^2)*(p w)^k := by
    filter_upwards [hp₀,hd₀] with w hp hD
    rw [abs_of_nonneg (mul_nonneg hD.1 (pow_nonneg hp _))]
    exact mul_le_mul_of_nonneg_right hD.2 (pow_nonneg hp _)
  have hUp : Integrable (fun w => (K*u^2)*(p w)^k) P := hI.const_mul _
  have hProd : Integrable (fun w => d w*(p w)^k) P := hUp.mono'
    (hdM.mul hI.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (hd.mono fun _ h => by simpa only [Real.norm_eq_abs] using h)
  refine ⟨hProd,(integral_mono_ae hProd hUp (hd.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ (K*u^2)*(C*u^k) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (K*C)*u^(2+k) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_cube_of_le_one hu hu₁ (by omega))
      (mul_nonneg hK hC)

end LevyProbe
