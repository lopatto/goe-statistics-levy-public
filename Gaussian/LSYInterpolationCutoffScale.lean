module

public import Gaussian.InterpolationSymmetricCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Source-scale arithmetic and exact integer labels for the symmetric bulk cutoff. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- The full interpolation scales force enough discrete ranks inside the
source bulk, with room on both sides of the central index. -/
theorem eventually_lsy_symmetricBulkCutoff_budget {a q : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1/4) (hq : 0 < q) (hq₁ : q ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℝ, 0 < G → G ≤ 1 → (n : ℝ)⁻¹ ≤ G^2 →
      ⌊a*(n : ℝ)*(q*G)/2⌋₊ ≤ (n-1)/2 ∧ 4 ≤ a*(n : ℝ)*(q*G) := by
  have hGrow := ((tendsto_rpow_atTop (by norm_num : 0 < (1/2 : ℝ))).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_gt_atTop (4/(a*q))
  filter_upwards [eventually_ge_atTop (4 : ℕ),hGrow] with n hn hGrow
  intro G hG hG₁ hIG
  let N : ℝ := n
  have hN : 0 < N := Nat.cast_pos.mpr (by omega)
  have hN₄ : 4 ≤ N := by unfold N; exact_mod_cast hn
  have hD : a*N*(q*G)/2 ≤ N/8 := by
    have hQ : q*G ≤ 1 := mul_le_one₀ hq₁ hG.le hG₁
    have hA : a*N ≤ N/4 := (mul_le_mul_of_nonneg_right ha₁ hN.le).trans_eq (by ring)
    have h := mul_le_mul hA hQ (mul_nonneg hq.le hG.le) (by positivity : 0 ≤ N/4)
    linarith only [h]
  let k := (n-1)/2
  have hk : n ≤ 2*k+2 := by unfold k; omega
  have hkR : N ≤ 2*(k : ℝ)+2 := by unfold N; exact_mod_cast hk
  have hCut : N/8 ≤ (k : ℝ) := by linarith only [hN₄,hkR]
  have hM : 1 ≤ N*G^2 := by
    have h := mul_le_mul_of_nonneg_left hIG hN.le
    rwa [mul_inv_cancel₀ hN.ne'] at h
  have hPow : Real.sqrt N ≤ N*G := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hN.le hG.le)).mp
    rw [Real.sq_sqrt hN.le,mul_pow]
    have h := mul_le_mul_of_nonneg_left hM hN.le
    nlinarith only [h]
  have ht : 4/(a*q) < Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact hGrow
  have hB : 4 ≤ a*N*(q*G) := by
    have h := (div_le_iff₀ (mul_pos ha hq)).1 (ht.le.trans hPow)
    exact h.trans_eq (by ring)
  exact ⟨Nat.floor_le_of_le (hD.trans hCut),hB⟩

/-- The symmetric integer cutoffs become real endpoints `center±k` of
an actual finite rank interval. -/
theorem exists_symmetric_rank_endpoints {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hK : k ≤ (n-1)/2) :
    ∃ lo hi : Fin n, lo < hi ∧
      (lo : ℝ) = (((n-1)/2 : ℕ) : ℝ)-(k : ℝ) ∧
      (hi : ℝ) = (((n-1)/2 : ℕ) : ℝ)+(k : ℝ) := by
  let c := (n-1)/2
  let lo : Fin n := ⟨c-k,by unfold c at *; omega⟩
  let hi : Fin n := ⟨c+k,by unfold c at *; omega⟩
  have hK' : k ≤ c := hK
  refine ⟨lo,hi,?_,?_,?_⟩
  · change c-k < c+k
    omega
  · change ((c-k : ℕ):ℝ) = _
    exact Nat.cast_sub hK'
  · change ((c+k : ℕ):ℝ) = _
    exact Nat.cast_add _ _

end LevyProbe
