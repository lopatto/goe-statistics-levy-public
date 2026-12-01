module

public import Gaussian.ShortRangeBlockMeans
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pointwise half-Sobolev bound on an interior particle block. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: the symmetric index window about a label. -/
def shortRangeIndexBlock {n : ℕ} (center : Fin n) (radius : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => Nat.dist center.val j.val ≤ radius)

theorem center_mem_shortRangeIndexBlock {n : ℕ} (i : Fin n) (r : ℕ) :
    i ∈ shortRangeIndexBlock i r := by simp [shortRangeIndexBlock]

theorem shortRangeIndexBlock_zero {n : ℕ} (i : Fin n) : shortRangeIndexBlock i 0 = {i} := by
  ext j
  simp only [shortRangeIndexBlock, Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero, Finset.mem_singleton]
  exact ⟨fun h => (Fin.ext (Nat.eq_of_dist_eq_zero h)).symm, fun h => by subst j; simp⟩

theorem card_shortRangeIndexBlock {n : ℕ} (i : Fin n) (r : ℕ)
    (hLeft : r ≤ i.val) (hRight : i.val + r < n) : (shortRangeIndexBlock i r).card = 2 * r + 1 := by
  have hImage : (shortRangeIndexBlock i r).image Fin.val = Finset.Icc (i.val - r) (i.val + r) := by
    ext j
    constructor
    · intro hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hd := (Finset.mem_filter.mp hk).2
      have h₁ := Nat.dist_tri_left' i.val k.val
      have h₂ := Nat.dist_tri_right i.val k.val
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hj
      obtain ⟨hLo, hHi⟩ := Finset.mem_Icc.mp hj
      let k : Fin n := ⟨j, hHi.trans_lt hRight⟩
      apply Finset.mem_image.mpr
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      change Nat.dist i.val j ≤ r
      unfold Nat.dist
      omega
  have hCards := congrArg Finset.card hImage
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hCards
  omega

/-- `universalityperturbation2`: the squared difference from a symmetric
bulk mean is bounded by the ordered-edge Dirichlet energy times the
square of the number of dyadic scales (LSY v4 (D.4) and (3.169)). -/
theorem sq_sub_shortRangeIndexBlockMean_le {n : ℕ} (rate : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (center : Fin n) (radius : ℕ) (hLeft : radius ≤ center.val) (hRight : center.val + radius < n)
    {c : ℝ} (hc : 0 < c) (hRate : ∀ i j, 0 ≤ rate i j)
    (hLower : ∀ i ∈ shortRangeIndexBlock center radius, ∀ j ∈ shortRangeIndexBlock center radius,
      i ≠ j → c * ((Nat.dist i.val j.val : ℝ)^2)⁻¹ ≤ rate i j) :
    (f center - shortRangeBlockMean (shortRangeIndexBlock center radius) f)^2 ≤
      ((Nat.clog 2 (radius + 1) : ℕ) : ℝ)^2 * (4 / c) * shortRangeDirichletEnergy rate f := by
  let levels := Nat.clog 2 (radius + 1)
  let r (j : ℕ) := min radius (2^j - 1)
  let blocks (j : ℕ) := shortRangeIndexBlock center (r j)
  have hBound (j : ℕ) : r j ≤ radius := min_le_left _ _
  have hMono (j : ℕ) : r j ≤ r (j + 1) := by
    apply min_le_min_left
    exact Nat.sub_le_sub_right (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (Nat.le_succ j)) _
  have hGrow (j : ℕ) : r (j + 1) ≤ 2 * r j + 1 := by
    by_cases hj : radius ≤ 2^j - 1
    · refine (hBound (j + 1)).trans ?_
      change radius ≤ 2 * min radius (2^j - 1) + 1
      rw [min_eq_left hj]
      omega
    · have hPow : 0 < (2 : ℕ)^j := by positivity
      have hStep : r (j + 1) ≤ 2^(j + 1) - 1 := min_le_right _ _
      rw [pow_succ] at hStep
      have hR : r j = 2^j - 1 := min_eq_right (le_of_not_ge hj)
      omega
  have hStart : blocks 0 = {center} := by simp [blocks, r, shortRangeIndexBlock_zero]
  have hEnd : blocks levels = shortRangeIndexBlock center radius := by
    have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (radius + 1)
    have hR : radius ≤ 2^levels - 1 := by dsimp [levels]; omega
    simp only [blocks, r, min_eq_left hR]
  have hLarge (j : ℕ) {i : Fin n} (hi : i ∈ blocks j) : i ∈ shortRangeIndexBlock center radius := by
    have h : Nat.dist center.val i.val ≤ r j := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (hBound j)⟩
  have hCard (j : ℕ) : ((blocks j).card : ℝ) = 2 * (r j : ℝ) + 1 := by
    change ((shortRangeIndexBlock center (r j)).card : ℝ) = _
    have hR := hBound j
    rw [card_shortRangeIndexBlock center (r j) ((hBound j).trans hLeft) (by omega)]
    push_cast
    ring
  have hEdge (m : ℕ) (_ : m < levels) (i : Fin n) (hi : i ∈ blocks m)
      (j : Fin n) (hj : j ∈ blocks (m + 1)) (hne : i ≠ j) :
      1 ≤ (4 / c) * (((blocks m).card : ℝ) * ((blocks (m + 1)).card : ℝ)) * rate i j := by
    let d : ℝ := Nat.dist i.val j.val
    let u : ℝ := r m
    let v : ℝ := r (m + 1)
    have hd : 0 < d := by
      dsimp only [d]
      exact_mod_cast Nat.dist_pos_of_ne (fun h => hne (Fin.ext h))
    have hu : 0 ≤ u := Nat.cast_nonneg _
    have hv : 0 ≤ v := Nat.cast_nonneg _
    have huv : u ≤ v := by
      dsimp only [u, v]
      exact_mod_cast hMono m
    have hGrowth : v ≤ 2 * u + 1 := by
      dsimp only [u, v]
      exact_mod_cast hGrow m
    have hdBound : d ≤ 2 * v := by
      have hTri := Nat.dist.triangle_inequality i.val center.val j.val
      rw [Nat.dist_comm i.val center.val] at hTri
      have hI := (Finset.mem_filter.mp hi).2
      have hJ := (Finset.mem_filter.mp hj).2
      have hCurve : Nat.dist i.val j.val ≤ r (m + 1) + r (m + 1) :=
        hTri.trans (add_le_add (hI.trans (hMono m)) hJ)
      rw [two_mul]
      dsimp only [d, v]
      exact_mod_cast hCurve
    have hSq₁ := (sq_le_sq₀ hd.le (by positivity : 0 ≤ 2 * v)).mpr hdBound
    have hSq₂ : v^2 ≤ (2 * u + 1) * (2 * v + 1) := by
      rw [pow_two]
      exact mul_le_mul hGrowth (by linarith only [hv]) hv (by positivity)
    have hdSq : d^2 ≤ 4 * ((2 * u + 1) * (2 * v + 1)) := by
      nlinarith only [hSq₁, hSq₂]
    rw [hCard m, hCard (m + 1)]
    change 1 ≤ (4 / c) * ((2 * u + 1) * (2 * v + 1)) * rate i j
    calc
      _ ≤ 4 * ((2 * u + 1) * (2 * v + 1)) * (d^2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hd), one_mul]
        exact hdSq
      _ = (4 / c) * ((2 * u + 1) * (2 * v + 1)) * (c * (d^2)⁻¹) := by
        field_simp [hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hLower i (hLarge m hi) j (hLarge (m + 1) hj) hne)
        (by positivity)
  have h := sq_sub_shortRangeBlockMean_le_of_chain rate f center blocks levels hStart
    (by positivity : 0 ≤ 4 / c) hRate (fun j => ⟨center, center_mem_shortRangeIndexBlock center (r j)⟩) hEdge
  rw [hEnd] at h
  exact h

end LevyProbe
