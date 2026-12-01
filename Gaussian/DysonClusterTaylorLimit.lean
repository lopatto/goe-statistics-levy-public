module

public import Gaussian.DysonClusterRemainderGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact component variance in the vanishing expected cluster Taylor error. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal Topology

namespace LevyProbe

/-- For a fixed variance rate, the first six Gaussian moments bound the
indicator-weighted Taylor error uniformly across all sufficiently fine grids. -/
theorem eventually_integrable_tendsto_dysonCluster_taylorRemainders
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {a b : ℝ} (t : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (ht : ∀ k, Monotone (t k))
    (hLeft : ∀ k, t k 0 = a) (hRight : ∀ k, t k (m k) = b)
    {μ : ℕ → ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    (hMesh : ∀ k j, j < m k → t k (j+1)-t k j ≤ μ k)
    (X B D : ℕ → ℕ → Ω → ι → ℝ) (G : ℕ → ℕ → Set Ω)
    (hG : ∀ k j, MeasurableSet (G k j))
    (hX : ∀ k j, AEMeasurable (X k j) P) (hD : ∀ k j, j < m k → AEMeasurable (D k j) P)
    {v : ℝ≥0} (hv : 0 < v) {J M K : ℝ} (hJ : 0 ≤ J) (hM : 0 ≤ M) (hK : 0 ≤ K)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (h₁ : ∀ r, |deriv f r| ≤ M) (h₂ : ∀ r, |deriv (deriv f) r| ≤ M)
    (h₃ : ∀ r, |iteratedDeriv 3 f r| ≤ M) :
    let δ (k j : ℕ) := t k (j+1)-t k j
    let hδ (k j : ℕ) : 0 ≤ δ k j := sub_nonneg.mpr (ht k (Nat.le_succ j))
    let e (k j : ℕ) := (G k j).indicator (fun w => dysonClusterTaylorRemainder f (X k j w) (B k j w) (D k j w))
    (∀ k j, j < m k → HasLaw (B k j)
      (Measure.pi fun _ : ι => gaussianReal 0 ⟨(v:ℝ)*δ k j,mul_nonneg v.coe_nonneg (hδ k j)⟩) P) →
    (∀ k j, j < m k → ∀ᵐ w ∂P, ‖D k j w‖ ≤ J*δ k j) →
    (∀ k j, ∀ᵐ w ∂P, w ∈ G k j → ‖X k j w‖ ≤ K) →
    (∀ᶠ k in atTop, ∀ j < m k, Integrable (e k j) P) ∧
      Tendsto (fun k => ∑ j ∈ Finset.range (m k), ∫ w, |e k j w| ∂P) atTop (𝓝 0) := by
  intro δ hδ e hB hDrift hSafe
  let L := J/(v:ℝ)
  have hv' : 0 < (v:ℝ) := hv
  have hL : 0 ≤ L := div_nonneg hJ hv'.le
  obtain ⟨C,hC,hEst⟩ := exists_integrable_dysonClusterTaylorRemainder_le (Ω := Ω) (ι := ι) hf hM hK hL h₁ h₂ h₃
  have hFine : ∀ᶠ k in atTop, μ k < (v:ℝ)⁻¹ := hμ.eventually_lt_const (inv_pos.mpr hv')
  have hCell : ∀ᶠ k in atTop, ∀ j < m k, Integrable (e k j) P ∧
      (∫ w, |e k j w| ∂P) ≤ (C*(Real.sqrt (v:ℝ))^3)*(Real.sqrt (δ k j))^3 := by
    filter_upwards [hFine] with k hk j hj
    let vj : ℝ≥0 := ⟨(v:ℝ)*δ k j,mul_nonneg v.coe_nonneg (hδ k j)⟩
    have hVar : (vj:ℝ) = (v:ℝ)*δ k j := rfl
    have hvj : vj ≤ 1 := by
      change (vj:ℝ) ≤ 1
      rw [hVar]
      calc
        _ ≤ (v:ℝ)*(v:ℝ)⁻¹ := mul_le_mul_of_nonneg_left
          ((hMesh k j hj).trans (le_of_lt hk)) hv'.le
        _ = _ := mul_inv_cancel₀ hv'.ne'
    have hD' : ∀ᵐ w ∂P, ‖D k j w‖ ≤ L*(vj:ℝ) := by
      have he : L*(vj:ℝ) = J*δ k j := by
        rw [hVar]
        unfold L
        field_simp [hv'.ne']
      simpa only [he] using hDrift k j hj
    obtain ⟨hI,hE⟩ := hEst hvj (X k j) (B k j) (D k j) (G k j) (hG k j) (hX k j) (hD k j hj)
      (hB k j hj) (hSafe k j) hD'
    refine ⟨hI,hE.trans_eq ?_⟩
    rw [hVar,Real.sqrt_mul hv'.le,mul_pow,mul_assoc]
  refine ⟨hCell.mono fun k hk j hj => (hk j hj).1,?_⟩
  exact tendsto_integral_abs_sum_dysonClusterRemainder (by positivity) t m ht hLeft hRight
    μ hμ hMesh e (hCell.mono fun k hk j hj => (hk j hj).2)

end LevyProbe
