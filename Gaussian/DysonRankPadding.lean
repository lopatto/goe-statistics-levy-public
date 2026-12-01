module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-! Appendix C: padding places any native rank at the same central index.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Place the native ordered block into `2N−1` ranks, sending its chosen
center to the middle rank. The left ghost count is `N−1−center`. -/
def dysonPaddedRank {n : ℕ} (center : Fin (n+1)) : Fin (n+1) ↪o Fin (2*n+1) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨n-center.val+i.val,by have := i.isLt; omega⟩) (by
      intro i j hij
      change n-center.val+i.val < n-center.val+j.val
      exact Nat.add_lt_add_left hij _)

@[simp] theorem dysonPaddedRank_val {n : ℕ} (center i : Fin (n+1)) :
    (dysonPaddedRank center i).val = n-center.val+i.val := rfl

@[simp] theorem dysonPaddedRank_center {n : ℕ} (center : Fin (n+1)) :
    (dysonPaddedRank center center).val = n := by
  rw [dysonPaddedRank_val,Nat.sub_add_cancel (by have := center.isLt; omega)]

/-- The native block is the full consecutive interval between the two ghost blocks. -/
theorem mem_range_dysonPaddedRank_iff {n : ℕ} (center : Fin (n+1)) (j : Fin (2*n+1)) :
    j ∈ range (dysonPaddedRank center) ↔
      n-center.val ≤ j.val ∧ j.val < n-center.val+(n+1) := by
  constructor
  · rintro ⟨i,rfl⟩
    rw [dysonPaddedRank_val]
    have := i.isLt
    omega
  · rintro ⟨hlo,hhi⟩
    let i : Fin (n+1) := ⟨j.val-(n-center.val),by omega⟩
    refine ⟨i,Fin.ext ?_⟩
    rw [dysonPaddedRank_val]
    dsimp only [i]
    omega

/-- The two padded endpoints use the same rank whenever the original
ranks have the same displacement from their respective centers. -/
theorem dysonPaddedRank_eq_of_same_offset {n : ℕ} {c d i j : Fin (n+1)}
    (h : (i.val:ℤ)-(c.val:ℤ) = (j.val:ℤ)-(d.val:ℤ)) :
    dysonPaddedRank c i = dysonPaddedRank d j := by
  apply Fin.ext
  rw [dysonPaddedRank_val,dysonPaddedRank_val]
  have hc := c.isLt
  have hd := d.isLt
  omega

/-- The native start occupies the central consecutive block. Ghost starts
form two distant arithmetic progressions with separation at least `gap`. -/
def dysonPaddedStart {n : ℕ} (center : Fin (n+1)) (outer gap : ℝ)
    (x : Fin (n+1) → ℝ) (j : Fin (2*n+1)) : ℝ :=
  if j.val < n-center.val then
    -outer-(((2*n+1:ℕ):ℝ)-(j.val:ℝ))*gap
  else if hj : j.val < n-center.val+(n+1) then
    x ⟨j.val-(n-center.val),by omega⟩
  else outer+(j.val:ℝ)*gap

@[simp] theorem dysonPaddedStart_native {n : ℕ} (center : Fin (n+1)) (outer gap : ℝ)
    (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    dysonPaddedStart center outer gap x (dysonPaddedRank center i) = x i := by
  have hi := i.isLt
  have hLeft : ¬(dysonPaddedRank center i).val < n-center.val := by
    rw [dysonPaddedRank_val]
    omega
  have hMiddle : (dysonPaddedRank center i).val < n-center.val+(n+1) := by
    rw [dysonPaddedRank_val]
    omega
  unfold dysonPaddedStart
  rw [ite_eq_right hLeft,dite_eq_left hMiddle]
  exact congrArg x (Fin.ext (by dsimp only; rw [dysonPaddedRank_val]; omega))

theorem dysonPaddedStart_left_le {n : ℕ} (center : Fin (n+1)) (outer : ℝ)
    {gap : ℝ} (hGap : 0 ≤ gap) (x : Fin (n+1) → ℝ) {j : Fin (2*n+1)}
    (hj : j.val < n-center.val) : dysonPaddedStart center outer gap x j ≤ -outer := by
  unfold dysonPaddedStart
  rw [ite_eq_left hj]
  have hJ : (j.val:ℝ) ≤ ((2*n+1:ℕ):ℝ) := by exact_mod_cast j.isLt.le
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hJ) hGap)

theorem le_dysonPaddedStart_right {n : ℕ} (center : Fin (n+1)) (outer : ℝ)
    {gap : ℝ} (hGap : 0 ≤ gap) (x : Fin (n+1) → ℝ) {j : Fin (2*n+1)}
    (hj : n-center.val+(n+1) ≤ j.val) : outer ≤ dysonPaddedStart center outer gap x j := by
  unfold dysonPaddedStart
  rw [ite_eq_right (show ¬j.val < n-center.val by omega),dite_eq_right (not_lt.mpr hj)]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hGap)

/-- Arbitrary strict native starts remain ordered after adding distant ghosts. -/
theorem strictMono_dysonPaddedStart {n : ℕ} (center : Fin (n+1)) {outer gap : ℝ}
    (hOuter : 0 < outer) (hGap : 0 < gap) {x : Fin (n+1) → ℝ}
    (hx : StrictMono x) (hBound : ∀ i, |x i| < outer) :
    StrictMono (dysonPaddedStart center outer gap x) := by
  intro i j hij
  have hVal : i.val < j.val := hij
  have hCast : (i.val:ℝ) < (j.val:ℝ) := by exact_mod_cast hVal
  have hi : (i.val:ℝ) ≤ ((2*n+1:ℕ):ℝ) := by exact_mod_cast i.isLt.le
  unfold dysonPaddedStart
  split_ifs with hiL hjL hiM hjM
  · have h := mul_lt_mul_of_pos_right (sub_lt_sub_left hCast ((2*n+1:ℕ):ℝ)) hGap
    linarith only [h]
  · have hLow := (abs_lt.mp (hBound ⟨j.val-(n-center.val),by omega⟩)).1
    have hn := mul_nonneg (sub_nonneg.mpr hi) hGap.le
    linarith only [hLow,hn]
  · have hLeft := mul_nonneg (sub_nonneg.mpr hi) hGap.le
    have hRight := mul_nonneg (Nat.cast_nonneg j.val) hGap.le
    linarith only [hOuter,hLeft,hRight]
  · omega
  · exact hx (show i.val-(n-center.val) < j.val-(n-center.val) by omega)
  · have hHigh := (abs_lt.mp (hBound ⟨i.val-(n-center.val),by omega⟩)).2
    have hRight := mul_nonneg (Nat.cast_nonneg j.val) hGap.le
    linarith only [hHigh,hRight]
  · omega
  · omega
  · exact add_lt_add_right (mul_lt_mul_of_pos_right hCast hGap) outer

end LevyProbe
