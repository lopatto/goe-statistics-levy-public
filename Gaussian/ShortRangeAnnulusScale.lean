module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A particle-grid choice of the intermediate annular cutoff in the energy bound. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- `universalityperturbation2`: choosing the inner jump radius near
the geometric mean of the rigidity and smoothing scales balances the
annular quadrature and the local-curvature terms in LSY v4 (3.154).
Rounding to a grid point preserves the required gap and curvature
margins. -/
theorem exists_shortRangeAnnulusScale {mesh rigidity smoothing : ℝ}
    (hMesh : 0 < mesh) (hRigid : 0 ≤ rigidity) (hSmooth : 0 < smoothing)
    (hSmall : 16 * (rigidity + mesh) ≤ smoothing) :
    ∃ k : ℕ, 0 < k ∧ 4 * rigidity ≤ (k : ℝ) * mesh ∧
      (k : ℝ) * mesh ≤ smoothing / 2 ∧
      (rigidity + mesh) / ((k : ℝ) * mesh) ≤ Real.sqrt ((rigidity + mesh) / smoothing) ∧
      ((k : ℝ) * mesh) / smoothing ≤ 2 * Real.sqrt ((rigidity + mesh) / smoothing) := by
  let δ := rigidity + mesh
  let q := Real.sqrt (δ * smoothing)
  let k := ⌈q / mesh⌉₊
  have hδ : 0 < δ := add_pos_of_nonneg_of_pos hRigid hMesh
  have hq : 0 < q := Real.sqrt_pos_of_pos (mul_pos hδ hSmooth)
  have hqSq : q^2 = δ * smoothing := Real.sq_sqrt (mul_nonneg hδ.le hSmooth.le)
  have hLow : q ≤ (k : ℝ) * mesh := (div_le_iff₀ hMesh).mp (Nat.le_ceil _)
  have hHigh : (k : ℝ) * mesh ≤ q + mesh := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ q / mesh from div_nonneg hq.le hMesh.le)
    have h := mul_le_mul_of_nonneg_right hc.le hMesh.le
    change (k : ℝ) * mesh ≤ (q / mesh + 1) * mesh at h
    rwa [add_mul, div_mul_cancel₀ _ hMesh.ne', one_mul] at h
  have hk : 0 < k := by
    by_contra! hn
    have hz : k = 0 := Nat.eq_zero_of_le_zero hn
    rw [hz, Nat.cast_zero, zero_mul] at hLow
    exact (not_le_of_gt hq) hLow
  have hδq : 4 * δ ≤ q := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ 4 * δ) hq.le).mp
    have h := mul_le_mul_of_nonneg_left hSmall hδ.le
    change δ * (16 * δ) ≤ δ * smoothing at h
    nlinarith only [h, hqSq]
  have hqUp : q ≤ smoothing / 4 := by
    apply (sq_le_sq₀ hq.le (by positivity : 0 ≤ smoothing / 4)).mp
    have h := mul_le_mul_of_nonneg_right hSmall hSmooth.le
    change (16 * δ) * smoothing ≤ smoothing * smoothing at h
    nlinarith only [h, hqSq]
  have hMeshQ : mesh ≤ q := by dsimp [δ] at hδq; linarith only [hδq, hMesh, hRigid]
  have hUp : (k : ℝ) * mesh ≤ 2 * q := by linarith only [hHigh, hMeshQ]
  have hRatio : q / smoothing = Real.sqrt (δ / smoothing) := by
    have hRewrite : δ / smoothing = (δ * smoothing) / smoothing^2 := by field_simp [hSmooth.ne']
    rw [hRewrite, Real.sqrt_div (mul_nonneg hδ.le hSmooth.le), Real.sqrt_sq_eq_abs, abs_of_pos hSmooth]
  refine ⟨k, hk, ?_, ?_, ?_, ?_⟩
  · dsimp [δ] at hδq
    linarith only [hδq, hMesh, hLow]
  · linarith only [hUp, hqUp]
  · change δ / ((k : ℝ) * mesh) ≤ _
    rw [← hRatio]
    apply (div_le_div_iff₀ (hq.trans_le hLow) hSmooth).mpr
    have h := mul_le_mul_of_nonneg_left hLow hq.le
    nlinarith only [h, hqSq]
  · change (k : ℝ) * mesh / smoothing ≤ 2 * Real.sqrt (δ / smoothing)
    rw [← hRatio, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hUp hSmooth.le

end LevyProbe
