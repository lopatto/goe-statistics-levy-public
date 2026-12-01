module

public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Rigidity and the harmonic bound for the distant part of the Dyson drift. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: a classical gap at least four times the rigidity error
loses at most half its size after replacing both classical positions by particles. -/
theorem shortRange_gap_ge_half_of_rigidity {x y γ θ r : ℝ}
    (hx : |x - γ| ≤ r) (hy : |y - θ| ≤ r) (hr : 4 * r ≤ |γ - θ|) :
    |γ - θ| / 2 ≤ |x - y| := by
  have h := (abs_add_le (γ - x) ((x - y) + (y - θ))).trans
    (add_le_add le_rfl (abs_add_le (x - y) (y - θ)))
  rw [show γ - x + (x - y + (y - θ)) = γ - θ by ring,
    abs_sub_comm γ x] at h
  linarith only [h, hx, hy, hr]

private theorem shortRange_sum_inv_label_le {n : ℕ} (i : Fin n) (J : Finset (Fin n)) :
    (∑ j ∈ J, (((j.val - i.val) + (i.val - j.val) : ℕ) : ℝ)⁻¹) ≤
      2 * (1 + Real.log (n : ℝ)) := by
  let Jr := J.filter (fun j => i.val < j.val)
  let Jl := J.filter (fun j => j.val < i.val)
  let dist (j : Fin n) := ((j.val - i.val) + (i.val - j.val) : ℕ)
  let R (j : Fin n) := j.val - i.val
  let L (j : Fin n) := i.val - j.val
  have hR (j : Fin n) (hj : j ∈ Jr) : i.val < j.val := (Finset.mem_filter.mp hj).2
  have hL (j : Fin n) (hj : j ∈ Jl) : j.val < i.val := (Finset.mem_filter.mp hj).2
  have hOneSide (S : Finset (Fin n)) (e : Fin n → ℕ) (he : Set.InjOn e S)
      (heRange : ∀ j ∈ S, e j ∈ Finset.Icc 1 n) (heDist : ∀ j ∈ S, dist j = e j) :
      (∑ j ∈ S, (dist j : ℝ)⁻¹) ≤ 1 + Real.log (n : ℝ) := by
    have hSum : (∑ j ∈ S, (dist j : ℝ)⁻¹) ≤ ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_injOn e he
      · intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact heRange k hk
      · intro j hj
        rw [heDist j hj]
      · exact fun j _ _ => inv_nonneg.mpr (Nat.cast_nonneg j)
    refine hSum.trans ?_
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log n
  have hRight := hOneSide Jr R
    (fun j hj k hk he => Fin.ext (by dsimp [R] at he; have := hR j hj; have := hR k hk; omega))
    (fun j hj => Finset.mem_Icc.2 (by dsimp [R]; have := hR j hj; omega))
    (fun j hj => by dsimp [R, dist]; have := hR j hj; omega)
  have hLeft := hOneSide Jl L
    (fun j hj k hk he => Fin.ext (by dsimp [L] at he; have := hL j hj; have := hL k hk; omega))
    (fun j hj => Finset.mem_Icc.2 (by dsimp [L]; have := hL j hj; omega))
    (fun j hj => by dsimp [L, dist]; have := hL j hj; omega)
  have hFull : (∑ j ∈ J, (dist j : ℝ)⁻¹) =
      (∑ j ∈ Jr, (dist j : ℝ)⁻¹) + (∑ j ∈ Jl, (dist j : ℝ)⁻¹) := by
    simp only [Jr, Jl, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i.val j.val with h | h | h
    · simp [h, not_lt_of_gt h]
    · simp [dist, h]
    · simp [h, not_lt_of_gt h]
  rw [hFull]
  linarith only [hRight, hLeft]

/-- `universalityperturbation2`: if the selected distant neighbors have gaps bounded below
linearly in their label distance, their normalized Dyson drift is logarithmically bounded.
The coefficient `A` is the inverse lower spacing constant. -/
theorem abs_shortRange_farRepulsion_le {n : ℕ} (i : Fin n) (J : Finset (Fin n))
    (x : Fin n → ℝ) {N A : ℝ} (hN : 0 < N) (hA : 0 < A)
    (hGap : ∀ j ∈ J, j ≠ i →
      (((j.val - i.val) + (i.val - j.val) : ℕ) : ℝ) / A ≤ N * |x i - x j|) :
    |∑ j ∈ J, (N * (x i - x j))⁻¹| ≤ 2 * A * (1 + Real.log (n : ℝ)) := by
  calc
    _ ≤ ∑ j ∈ J, |(N * (x i - x j))⁻¹| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J, A * (((j.val - i.val) + (i.val - j.val) : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases he : j = i
      · subst j
        simp
      have hdiff : j.val ≠ i.val := fun h => he (Fin.ext h)
      have hD : 0 < (j.val - i.val) + (i.val - j.val) := by omega
      rw [abs_inv, abs_mul, abs_of_pos hN]
      calc
        _ ≤ ((((j.val - i.val) + (i.val - j.val) : ℕ) : ℝ) / A)⁻¹ :=
          inv_anti₀ (div_pos (by exact_mod_cast hD) hA) (hGap j hj he)
        _ = _ := by rw [inv_div, div_eq_mul_inv]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ A * (2 * (1 + Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (shortRange_sum_inv_label_le i J) hA.le
        _ = _ := by ring

end LevyProbe
