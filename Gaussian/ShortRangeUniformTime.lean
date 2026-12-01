module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extending comparison estimates to all nearby times through a finite grid. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace LevyProbe

/-- A time interval has an equally spaced grid with `m+1` nodes and
covering error at most the interval length divided by `m`. -/
theorem exists_shortRange_uniform_time_grid {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m) :
    ∃ grid : Finset ℝ, grid.card ≤ m+1 ∧ ↑grid ⊆ Icc a b ∧
      ∀ t ∈ Icc a b, ∃ q ∈ grid, |t-q| ≤ (b-a)/(m : ℝ) := by
  let h := (b-a)/(m : ℝ)
  let q (i : ℕ) := a + (i : ℝ)*h
  let grid := (Finset.range (m+1)).image q
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hm'
  have hmH : (m : ℝ)*h = b-a := by
    unfold h
    field_simp [hm'.ne']
  have hGrid (i : ℕ) (hi : i ≤ m) : q i ∈ Icc a b := by
    have hLo : 0 ≤ (i : ℝ)*h := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hHi : (i : ℝ)*h ≤ (m : ℝ)*h := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh.le
    change a ≤ a + (i : ℝ)*h ∧ a + (i : ℝ)*h ≤ b
    exact ⟨by linarith only [hLo], by linarith only [hHi, hmH]⟩
  refine ⟨grid, Finset.card_image_le.trans_eq (Finset.card_range _), ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact hGrid j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · intro t ht
    let x := (t-a)/h
    let i := ⌊x⌋₊
    have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht.1) hh.le
    have hxTop : x ≤ (m : ℝ) := by
      apply (div_le_iff₀ hh).mpr
      linarith only [ht.2, hmH]
    have hi : i ≤ m := by
      have hI := Nat.floor_le_floor hxTop
      simpa only [Nat.floor_natCast] using hI
    have hIlo := (le_div_iff₀ hh).mp (Nat.floor_le hx)
    have hIhi := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one x)
    refine ⟨q i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩, ?_⟩
    have hLo : q i ≤ t := by dsimp [q]; linarith only [hIlo]
    rw [abs_of_nonneg (sub_nonneg.mpr hLo)]
    change t - (a+(i : ℝ)*h) ≤ h
    linarith only [hIhi]

/-- `universalityperturbation2`: a polynomially fine time grid and
Lipschitz bounds on the common good event extend the comparison from
individual times to every nearby time. -/
theorem measure_bad_shortRange_uniform_time_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Set ℝ) (grid : Finset ℝ) (hGrid : ↑grid ⊆ S)
    {mesh : ℝ} (hCover : ∀ t ∈ S, ∃ q ∈ grid, |t-q| ≤ mesh)
    (x p : ℝ → Ω → ℝ) (good : Set Ω) {ε₀ ε : ℝ≥0∞} (hGood : μ goodᶜ ≤ ε₀)
    {error Lx Lp : ℝ} (hLx : 0 ≤ Lx) (hLp : 0 ≤ Lp)
    (hX : ∀ ω ∈ good, ∀ t ∈ S, ∀ q ∈ S, |x t ω - x q ω| ≤ Lx * |t-q|)
    (hP : ∀ ω ∈ good, ∀ t ∈ S, ∀ q ∈ S, |p t ω - p q ω| ≤ Lp * |t-q|)
    (hSection : ∀ q ∈ grid, μ {ω | error < |x q ω - p q ω|} ≤ ε) :
    μ {ω | ∃ t ∈ S, error + (Lx + Lp)*mesh < |x t ω - p t ω|} ≤
      ε₀ + (grid.card : ℝ≥0∞) * ε := by
  let bad (q : ℝ) : Set Ω := {ω | error < |x q ω - p q ω|}
  have hSub : {ω | ∃ t ∈ S, error + (Lx + Lp)*mesh < |x t ω - p t ω|} ⊆
      goodᶜ ∪ ⋃ q ∈ grid, bad q := by
    rintro ω ⟨t, ht, hError⟩
    by_cases hw : ω ∈ good
    · obtain ⟨q, hq, hDist⟩ := hCover t ht
      apply mem_union_right
      refine mem_iUnion₂.mpr ⟨q, hq, ?_⟩
      by_contra hqerr
      have hLocal : |x q ω - p q ω| ≤ error := le_of_not_gt hqerr
      have hx := (hX ω hw t ht q (hGrid hq)).trans (mul_le_mul_of_nonneg_left hDist hLx)
      have hp := (hP ω hw t ht q (hGrid hq)).trans (mul_le_mul_of_nonneg_left hDist hLp)
      have ht' : |x t ω - p t ω| ≤ Lx*mesh + (error + Lp*mesh) := by
        refine (abs_sub_le (x t ω) (x q ω) (p t ω)).trans (add_le_add hx ?_)
        refine (abs_sub_le (x q ω) (p q ω) (p t ω)).trans (add_le_add hLocal ?_)
        rwa [abs_sub_comm]
      linarith only [hError, ht']
    · exact mem_union_left _ hw
  have hSum : μ (⋃ q ∈ grid, bad q) ≤ (grid.card : ℝ≥0∞) * ε := by
    calc
      _ ≤ ∑ q ∈ grid, μ (bad q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _q ∈ grid, ε := Finset.sum_le_sum hSection
      _ = _ := by simp [nsmul_eq_mul]
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hGood hSum))

end LevyProbe
