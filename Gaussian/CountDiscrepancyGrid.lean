module

public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Extending finitely many count estimates to the whole real line. -/

@[expose] public section

noncomputable section

namespace LevyProbe

/-- The equally spaced grid on the closed interval from `-r` to `r`. -/
def symmetricCountGrid (m : ℕ) (r : ℝ) (i : Fin (m + 1)) : ℝ := -r + 2 * r * i.val / m

theorem symmetricCountGrid_zero (m : ℕ) (r : ℝ) :
    symmetricCountGrid m r 0 = -r := by simp [symmetricCountGrid]

theorem symmetricCountGrid_last {m : ℕ} (hm : 0 < m) (r : ℝ) :
    symmetricCountGrid m r (Fin.last m) = r := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [symmetricCountGrid, Fin.val_last]
  field_simp [hm']
  ring

theorem abs_symmetricCountGrid_le {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) (i : Fin (m + 1)) :
    |symmetricCountGrid m r i| ≤ r := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hi : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hStep : 2 * r * i.val / m ≤ 2 * r :=
    (div_le_iff₀ hm').mpr (mul_le_mul_of_nonneg_left hi (by positivity))
  exact abs_le.mpr ⟨le_add_of_nonneg_right (by positivity), by unfold symmetricCountGrid; linarith only [hStep]⟩

private theorem symmetricCountGrid_bracket {m : ℕ} (hm : 0 < m) {r x : ℝ}
    (hr : 0 < r) (hlo : -r ≤ x) (hhi : x < r) :
    ∃ i j : Fin (m + 1), symmetricCountGrid m r i ≤ x ∧ x ≤ symmetricCountGrid m r j ∧
      symmetricCountGrid m r j - symmetricCountGrid m r i = 2 * r / m := by
  let y := (x + r) * (m : ℝ) / (2 * r)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr' : 0 < 2 * r := by positivity
  have hy₀ : 0 ≤ y := by
    unfold y
    exact div_nonneg (mul_nonneg (by linarith only [hlo]) hm'.le) hr'.le
  have hy₁ : y < (m : ℝ) := by
    unfold y
    refine (div_lt_iff₀ hr').mpr ?_
    have h := mul_lt_mul_of_pos_right (show x + r < 2 * r by linarith only [hhi]) hm'
    rwa [mul_comm (2 * r) (m : ℝ)] at h
  let k := ⌊y⌋₊
  have hk : k < m := (Nat.floor_lt hy₀).mpr hy₁
  have hk₀ : (k : ℝ) ≤ y := Nat.floor_le hy₀
  have hk₁ : y ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one y).le
  let i : Fin (m + 1) := ⟨k, by omega⟩
  let j : Fin (m + 1) := ⟨k + 1, by omega⟩
  refine ⟨i, j, ?_, ?_, ?_⟩
  · have h := (le_div_iff₀ hr').mp hk₀
    change -r + 2 * r * (k : ℝ) / m ≤ x
    have h' : 2 * r * (k : ℝ) / m ≤ x + r := (div_le_iff₀ hm').mpr (by rwa [mul_comm (2 * r)])
    linarith only [h']
  · have h := (div_le_iff₀ hr').mp hk₁
    change x ≤ -r + 2 * r * (((k + 1 : ℕ) : ℝ)) / m
    rw [Nat.cast_add, Nat.cast_one]
    have h' : x + r ≤ 2 * r * ((k : ℝ) + 1) / m := (le_div_iff₀ hm').mpr (by rwa [mul_comm (2 * r)])
    linarith only [h']
  · change -r + 2 * r * ((k + 1 : ℕ) : ℝ) / m - (-r + 2 * r * (k : ℝ) / m) = _
    push_cast
    ring

/-- A monotone count differs from its continuous comparison by at most
the largest grid discrepancy, the comparison tail, and one grid increment. -/
theorem abs_sub_le_of_symmetricCountGrid {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    {F G : ℝ → ℝ} {M L b D : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hF₀ : ∀ x, 0 ≤ F x) (hF₁ : ∀ x, F x ≤ M) (hG₀ : ∀ x, 0 ≤ G x) (hG₁ : ∀ x, G x ≤ M)
    (hL₀ : 0 ≤ L) (hGStep : ∀ x y, x ≤ y → G y - G x ≤ L * (y - x))
    (hb : 0 ≤ b) (hLeft : G (-r) ≤ b) (hRight : M - G r ≤ b)
    (hGrid : ∀ i : Fin (m + 1), |F (symmetricCountGrid m r i) - G (symmetricCountGrid m r i)| ≤ D) :
    ∀ x, |F x - G x| ≤ D + b + 2 * r * L / m := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hMesh : 0 ≤ 2 * r * L / m := by positivity
  have hD : 0 ≤ D := (abs_nonneg _).trans (hGrid 0)
  have hAtL := abs_le.mp (by simpa only [symmetricCountGrid_zero] using hGrid 0)
  have hAtR := abs_le.mp (by simpa only [symmetricCountGrid_last hm] using hGrid (Fin.last m))
  intro x
  by_cases hlo : x ≤ -r
  · apply abs_le.mpr
    have h1 := hF hlo
    have h2 := hG hlo
    constructor
    · linarith only [hAtL.1, hAtL.2, h1, h2, hF₀ x, hG₀ x, hLeft, hD, hMesh]
    · linarith only [hAtL.1, hAtL.2, h1, h2, hF₀ x, hG₀ x, hLeft, hD, hMesh]
  by_cases hhi : r ≤ x
  · apply abs_le.mpr
    have h1 := hF hhi
    have h2 := hG hhi
    constructor
    · linarith only [hAtR.1, hAtR.2, h1, h2, hF₁ x, hG₁ x, hRight, hD, hMesh]
    · linarith only [hAtR.1, hAtR.2, h1, h2, hF₁ x, hG₁ x, hRight, hD, hMesh]
  obtain ⟨i, j, hi, hj, hgap⟩ := symmetricCountGrid_bracket hm hr (le_of_not_ge hlo) (lt_of_not_ge hhi)
  let u := symmetricCountGrid m r i
  let v := symmetricCountGrid m r j
  have huv : u ≤ v := hi.trans hj
  have hFux := hF hi
  have hFxv := hF hj
  have hGux := hG hi
  have hGxv := hG hj
  have hGuv := hGStep u v huv
  have hGi := abs_le.mp (hGrid i)
  have hGj := abs_le.mp (hGrid j)
  change v - u = 2 * r / m at hgap
  have hStep : G v - G u ≤ 2 * r * L / m := by
    rw [hgap] at hGuv
    exact hGuv.trans_eq (by ring)
  exact abs_le.mpr ⟨by linarith only [hFux, hGxv, hGi.1, hStep, hb],
    by linarith only [hFxv, hGux, hGj.2, hStep, hb]⟩

end LevyProbe
