module

public import Gaussian.LSYMixedClassicalGrid

/-! The actual short-range annular block lies in a common centered classical grid. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- Any fixed enlargement of the active and cutoff label powers fits in
the classical comparison grid under the strict original hierarchy. -/
theorem eventually_lsy_enlarged_annular_labels_le_grid
    {a b ωA ωl ω₀ : ℝ} (hA : ωA < ω₀/2) (hl : ωl < ω₀/2) :
    ∀ᶠ n : ℕ in atTop, a*(n : ℝ)^ωA+b*(n : ℝ)^ωl ≤ (n : ℝ)^(ω₀/2) := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrowA := ((tendsto_rpow_atTop (sub_pos.mpr hA)).comp hCast).eventually_ge_atTop (2*a)
  have hGrowL := ((tendsto_rpow_atTop (sub_pos.mpr hl)).comp hCast).eventually_ge_atTop (2*b)
  filter_upwards [eventually_ge_atTop (1 : ℕ),hGrowA,hGrowL] with n hn hGrowA hGrowL
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hTerm (u k : ℝ) (h : 2*u ≤ (n : ℝ)^(ω₀/2-k)) :
      u*(n : ℝ)^k ≤ (n : ℝ)^(ω₀/2)/2 := by
    have hMul := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hN.le k)
    rw [← Real.rpow_add hN,sub_add_cancel] at hMul
    linarith only [hMul]
  linarith only [hTerm a ωA hGrowA,hTerm b ωl hGrowL]

/-- Particle rigidity and the classical grid bound produce one physical
line approximation on the whole enlarged block. In particular, the same
error controls signed differences to either anchor on that block. -/
theorem lsy_centered_particle_grid_and_anchor_gaps {n : ℕ}
    {γ z : Fin n → ℝ} {i₀ : Fin n} {W C R ρ : ℝ}
    (hClassical : ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ W →
      |γ i-γ i₀-(((i : ℝ)-(i₀ : ℝ))/(n : ℝ))/ρ| ≤ C)
    (hRigid : ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ W → |z i-(γ i-γ i₀)| ≤ R) :
    (∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ W →
      |z i-(((i : ℝ)-(i₀ : ℝ))/(n : ℝ))/ρ| ≤ C+R) ∧
    (∀ i j : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ W → |(j : ℝ)-(i₀ : ℝ)| ≤ W →
      |z i-z j-(((i : ℝ)-(j : ℝ))/(n : ℝ))/ρ| ≤ 2*(C+R)) := by
  let grid := fun i : Fin n => (((i : ℝ)-(i₀ : ℝ))/(n : ℝ))/ρ
  have hPoint (i : Fin n) (hi : |(i : ℝ)-(i₀ : ℝ)| ≤ W) : |z i-grid i| ≤ C+R :=
    ((abs_sub_le (z i) (γ i-γ i₀) (grid i)).trans
      (add_le_add (hRigid i hi) (hClassical i hi))).trans_eq (add_comm _ _)
  refine ⟨hPoint,?_⟩
  intro i j hi hj
  have hGap : z i-z j-(((i : ℝ)-(j : ℝ))/(n : ℝ))/ρ =
      (z i-grid i)-(z j-grid j) := by
    unfold grid
    ring
  rw [hGap]
  exact ((abs_sub _ _).trans (add_le_add (hPoint i hi) (hPoint j hj))).trans_eq (by ring)

end LevyProbe
