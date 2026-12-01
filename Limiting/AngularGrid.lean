module

public import Limiting.AngularWeightedProfile
import Mathlib.Algebra.Order.Floor.Semiring

/-! A finite deterministic mesh for uniform angular estimates. -/

@[expose] public section

noncomputable section

open Set
open scoped Real

namespace LevyProbe

/-- The equally spaced mesh of the normalized angular segment, including both endpoints. -/
def angularGridPoint (M : ℕ) (j : Fin (M + 1)) : AngularSegment := by
  refine ⟨(j.val : ℝ) / (M : ℝ), by positivity, ?_⟩
  by_cases hM : M = 0
  · simp [hM]
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))).2
    simpa only [one_mul] using (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt) :
      (j.val : ℝ) ≤ (M : ℝ))

/-- Every point belongs to a mesh interval with width at most `1/M`. -/
theorem exists_angularGridPoint_close {M : ℕ} (hM : 0 < M) (x : AngularSegment) :
    ∃ j : Fin (M + 1), |(x : ℝ) - (angularGridPoint M j : ℝ)| ≤ (M : ℝ)⁻¹ := by
  let m := (M : ℝ)
  let s := m * (x : ℝ)
  let k := ⌊s⌋₊
  have hm : 0 < m := Nat.cast_pos.mpr hM
  have hs : 0 ≤ s := mul_nonneg hm.le x.property.1
  have hsM : s ≤ m := by
    dsimp only [s]
    exact mul_le_of_le_one_right hm.le x.property.2
  have hk : (k : ℝ) ≤ s := Nat.floor_le hs
  have hkM : k ≤ M := Nat.cast_le.mp (hk.trans hsM)
  let j : Fin (M + 1) := ⟨k, Nat.lt_succ_iff.mpr hkM⟩
  refine ⟨j, ?_⟩
  change |(x : ℝ) - (k : ℝ) / m| ≤ m⁻¹
  have hLeft : (k : ℝ) / m ≤ (x : ℝ) := by
    apply (div_le_iff₀ hm).mpr
    exact hk.trans_eq (mul_comm _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr hLeft)]
  have hRight : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
  rw [← one_div]
  apply (le_div_iff₀ hm).mpr
  rw [sub_mul, div_mul_cancel₀ _ hm.ne', mul_comm (x : ℝ)]
  linarith

/-- A deterministic uniform estimate from mesh values and a Hölder modulus. -/
theorem norm_angularProfilePair_le_of_grid {M : ℕ} (hM : 0 < M) {s B H : ℝ}
    (hs : 0 ≤ s) (hB : 0 ≤ B) (hH : 0 ≤ H) (F : AngularProfilePair)
    (hValue : ∀ j : Fin (M + 1), ‖F.1 (angularGridPoint M j)‖ ≤ B)
    (hDeriv : ∀ j : Fin (M + 1), ‖F.2 (angularGridPoint M j)‖ ≤ B)
    (hV : ∀ x y : AngularSegment, ‖F.1 x - F.1 y‖ ≤ H * |(x : ℝ) - (y : ℝ)| ^ s)
    (hD : ∀ x y : AngularSegment, ‖F.2 x - F.2 y‖ ≤ H * |(x : ℝ) - (y : ℝ)| ^ s) :
    ‖F‖ ≤ B + H * ((M : ℝ)⁻¹) ^ s := by
  have hC : 0 ≤ B + H * ((M : ℝ)⁻¹) ^ s := by positivity
  have hProfile (f : C(AngularSegment, ℂ))
      (hNet : ∀ j : Fin (M + 1), ‖f (angularGridPoint M j)‖ ≤ B)
      (hLip : ∀ x y : AngularSegment, ‖f x - f y‖ ≤ H * |(x : ℝ) - (y : ℝ)| ^ s) :
      ‖f‖ ≤ B + H * ((M : ℝ)⁻¹) ^ s := by
    refine (ContinuousMap.norm_le f hC).2 ?_
    intro x
    obtain ⟨j, hj⟩ := exists_angularGridPoint_close hM x
    let y := angularGridPoint M j
    have hPow := Real.rpow_le_rpow (abs_nonneg ((x : ℝ) - (y : ℝ))) hj hs
    calc
      _ = ‖(f x - f y) + f y‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x - f y‖ + ‖f y‖ := norm_add_le _ _
      _ ≤ H * ((M : ℝ)⁻¹) ^ s + B :=
        add_le_add ((hLip x y).trans (mul_le_mul_of_nonneg_left hPow hH)) (hNet j)
      _ = _ := add_comm _ _
  change max ‖F.1‖ ‖F.2‖ ≤ _
  exact max_le (hProfile F.1 hValue hV) (hProfile F.2 hDeriv hD)

end LevyProbe
