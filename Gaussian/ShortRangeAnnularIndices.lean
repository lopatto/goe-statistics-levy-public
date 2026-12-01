module

public import Gaussian.TruncatedCauchyGridProfile
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Labels on opposite sides of a bulk particle's index annulus. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: a short-edge row in the bulk has at most
`2 * radius` off-diagonal entries. -/
theorem card_shortRange_neighbors_le {n : ℕ} (i : Fin n) (radius : ℕ) :
    (Finset.univ.filter (fun j : Fin n => j ≠ i ∧ Nat.dist i.val j.val ≤ radius)).card ≤ 2 * radius := by
  let neighbors := Finset.univ.filter (fun j : Fin n => j ≠ i ∧ Nat.dist i.val j.val ≤ radius)
  let I := Finset.Icc (i.val - radius) (i.val + radius)
  have hi : i.val ∈ I := Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩
  have hSub : neighbors.image Fin.val ⊆ I.erase i.val := by
    intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hne, hDist⟩ := (Finset.mem_filter.mp hl).2
    refine Finset.mem_erase.mpr ⟨fun h => hne (Fin.ext h), Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have h := Nat.dist_tri_left' i.val l.val
      omega
    · have h := Nat.dist_tri_right i.val l.val
      omega
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_erase_of_mem hi] at hCard
  change neighbors.card ≤ 2 * radius
  refine hCard.trans ?_
  dsimp only [I]
  rw [Nat.card_Icc]
  omega

/-- `universalityperturbation2`: the interior index annulus is the
disjoint pair of positive and negative label offsets. The lower bound
on the central label keeps the negative offsets inside the system. -/
theorem sum_shortRangeAnnulus_eq_pair_sum {n : ℕ} (i : Fin n) (inner count : ℕ)
    (hLeft : inner + count ≤ i.val) (plus minus : ℕ → Fin n)
    (hPlus : ∀ j < count, (plus j).val = i.val + (inner + (j + 1)))
    (hMinus : ∀ j < count, (minus j).val = i.val - (inner + (j + 1))) (F : Fin n → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n =>
      inner < Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ inner + count), F j) =
        ∑ j ∈ Finset.range count, (F (plus j) + F (minus j)) := by
  let S := Finset.univ.filter (fun j : Fin n =>
    inner < Nat.dist i.val j.val ∧ Nat.dist i.val j.val ≤ inner + count)
  let R := S.filter (fun j => i.val ≤ j.val)
  let L := S.filter (fun j => ¬ i.val ≤ j.val)
  have hRight : (∑ j ∈ R, F j) = ∑ j ∈ Finset.range count, F (plus j) := by
    symm
    refine Finset.sum_bij (fun j _ => plus j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      have hJ := Finset.mem_range.mp hj
      have h := hPlus j hJ
      have hPos : i.val ≤ (plus j).val := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hPos⟩
      rw [Nat.dist_eq_sub_of_le hPos, h]
      omega
    · intro j hj k hk h
      have hEq := congrArg Fin.val h
      rw [hPlus j (Finset.mem_range.mp hj), hPlus k (Finset.mem_range.mp hk)] at hEq
      omega
    · intro j hj
      obtain ⟨hMem, hOrder⟩ := Finset.mem_filter.mp hj
      have hdist := (Finset.mem_filter.mp hMem).2
      rw [Nat.dist_eq_sub_of_le hOrder] at hdist
      let k := j.val - i.val - inner - 1
      have hk : k < count := by dsimp [k]; omega
      refine ⟨k, Finset.mem_range.mpr hk, Fin.ext ?_⟩
      rw [hPlus k hk]
      dsimp [k]
      omega
  have hLeftSum : (∑ j ∈ L, F j) = ∑ j ∈ Finset.range count, F (minus j) := by
    symm
    refine Finset.sum_bij (fun j _ => minus j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      have h := hMinus j (Finset.mem_range.mp hj)
      have hOrder : (minus j).val < i.val := by have := Finset.mem_range.mp hj; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, not_le.mpr hOrder⟩
      rw [Nat.dist_eq_sub_of_le_right hOrder.le, h]
      have := Finset.mem_range.mp hj
      omega
    · intro j hj k hk h
      have hEq := congrArg Fin.val h
      rw [hMinus j (Finset.mem_range.mp hj), hMinus k (Finset.mem_range.mp hk)] at hEq
      have := Finset.mem_range.mp hj
      have := Finset.mem_range.mp hk
      omega
    · intro j hj
      obtain ⟨hMem, hOrder⟩ := Finset.mem_filter.mp hj
      have hdist := (Finset.mem_filter.mp hMem).2
      rw [Nat.dist_eq_sub_of_le_right (le_of_not_ge hOrder)] at hdist
      let k := i.val - j.val - inner - 1
      have hk : k < count := by dsimp [k]; omega
      refine ⟨k, Finset.mem_range.mpr hk, Fin.ext ?_⟩
      rw [hMinus k hk]
      dsimp [k]
      omega
  change (∑ j ∈ S, F j) = _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => i.val ≤ j.val), hRight, hLeftSum,
    Finset.sum_add_distrib]

/-- `universalityperturbation2`: the two oriented annular gaps differ
from the flat label distance by at most the two endpoint rigidity errors. -/
theorem abs_oriented_gap_sub_flat_le {n : ℕ} (left mesh : ℝ) (position : Fin n → ℝ)
    {i j : Fin n} {offset : ℕ} (hLabel : j.val = i.val + offset) :
    |position j - position i - (offset : ℝ) * mesh| ≤
      |position i - flatParticleGrid left mesh i| + |position j - flatParticleGrid left mesh j| := by
  have hFlat : flatParticleGrid left mesh j - flatParticleGrid left mesh i = (offset : ℝ) * mesh := by
    simp only [flatParticleGrid, hLabel, Nat.cast_add]
    ring
  rw [← hFlat, show position j - position i -
      (flatParticleGrid left mesh j - flatParticleGrid left mesh i) =
      -(position i - flatParticleGrid left mesh i) + (position j - flatParticleGrid left mesh j) by ring]
  simpa only [abs_neg] using abs_add_le (-(position i - flatParticleGrid left mesh i))
    (position j - flatParticleGrid left mesh j)

end LevyProbe
