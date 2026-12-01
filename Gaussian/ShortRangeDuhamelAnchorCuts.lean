module

public import Gaussian.ShortRangeKernelDuhamelTail
public import Gaussian.ShortRangeGeneratorMatrix

/-! Successive label cuts for the far-entry Duhamel comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped Matrix

namespace LevyProbe

/-- `universalityperturbation2`: an omitted jump crossing separated
bulk anchors has small rate. Together with the shorter kernel's
crossing bound, this controls all terms of the Duhamel expansion. -/
theorem ShortRangeKernelOn.abs_entry_le_of_anchor_rate_corridor {n : ℕ} {a b : ℝ}
    {cut tail : ℝ → Fin n → Fin n → ℝ} {U V : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ShortRangeKernelOn cut a b U)
    (hV : ShortRangeKernelOn (fun t i j => cut t i j + tail t i j) a b V)
    (hCut : ∀ i j, ContinuousOn (fun t => cut t i j) (Icc a b))
    (hTail : ∀ i j, ContinuousOn (fun t => tail t i j) (Icc a b))
    (hCutSym : ∀ t ∈ Icc a b, ∀ i j, cut t i j = cut t j i)
    (hTailSym : ∀ t ∈ Icc a b, ∀ i j, tail t i j = tail t j i)
    (hCutNonneg : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ cut t i j)
    (hTailNonneg : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ tail t i j)
    (source target : Fin n) (steps step speedRadius : ℕ)
    (hStep : speedRadius < step) (hRoom : source.val + (steps+1)*step ≤ target.val)
    {tailMass leakage gap : ℝ} (hTailMass : 0 ≤ tailMass) (hLeakage : 0 ≤ leakage) (hGap : 0 ≤ gap)
    (hTailNorm : ∀ t ∈ Icc a b, MatrixAbsSumBound (shortRangeGeneratorMatrix (tail t)) tailMass)
    (hCrossRate : ∀ t ∈ Icc a b, ∀ l ∈ Icc source target, ∀ r ∈ Icc source target,
      l < r → Nat.dist l.val r.val = step - speedRadius → ∀ i j, i ≤ l → r ≤ j → tail t i j ≤ gap)
    (hSpeed : ∀ p ∈ shortRangeTimeTriangle a b, ∀ l ∈ Icc source target, ∀ r ∈ Icc source target,
      l ≤ r → speedRadius < Nat.dist l.val r.val → ∀ i j, i ≤ l → r ≤ j →
      |U p.1 p.2 i j| ≤ leakage)
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b) :
    |V s t source target| ≤ (leakage + (leakage * tailMass + gap) * (t-s)) * Real.exp (tailMass * (t-s)) +
      (tailMass * (t-s))^(steps+1) / ((steps+1).factorial : ℝ) := by
  let cutPos (m : ℕ) := source.val + (m+1)*step
  let far (m : ℕ) := Finset.univ.filter (fun j : Fin n => cutPos m ≤ j.val)
  let near (m : ℕ) (_ : Fin n) := Finset.univ.filter (fun k : Fin n => cutPos (m+1) - speedRadius ≤ k.val)
  have hCutRoom (m : ℕ) (hm : m ≤ steps) : cutPos m ≤ target.val := by
    dsimp [cutPos]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right step (by omega)) _).trans hRoom
  have hCutGe (m : ℕ) : source.val ≤ cutPos m := Nat.le_add_right _ _
  have hStepEq (m : ℕ) : cutPos (m+1) = cutPos m + step := by
    simp only [cutPos, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hCutInc (m : ℕ) : cutPos m ≤ cutPos (m+1) := by rw [hStepEq]; omega
  have hNearWidth (m : ℕ) : cutPos (m+1) - speedRadius = cutPos m + (step - speedRadius) := by
    rw [hStepEq]
    omega
  have hTarget (m : ℕ) (hm : m ≤ steps) : target ∈ far m :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCutRoom m hm⟩
  have hStart (p : ℝ × ℝ) (hp : p ∈ shortRangeTimeTriangle a b) (j : Fin n) (hj : j ∈ far 0) :
      |U p.1 p.2 source j| ≤ leakage := by
    let r : Fin n := ⟨cutPos 0, (hCutRoom 0 (Nat.zero_le _)).trans_lt target.isLt⟩
    have hSource : source ≤ target := hRoom.trans' (Nat.le_add_right _ _)
    have hl : source ∈ Icc source target := ⟨le_rfl, hSource⟩
    have hr : r ∈ Icc source target := ⟨hCutGe 0, hCutRoom 0 (Nat.zero_le _)⟩
    have hDist : speedRadius < Nat.dist source.val r.val := by
      rw [Nat.dist_eq_sub_of_le hr.1]
      dsimp only [r, cutPos, Nat.zero_add, Nat.one_mul]
      omega
    exact hSpeed p hp source hl r hr hr.1 hDist source j le_rfl (Finset.mem_filter.mp hj).2
  have hUSmall (m : ℕ) (hm : m < steps) (p : ℝ × ℝ) (hp : p ∈ shortRangeTimeTriangle a b)
      (j : Fin n) (hj : j ∈ far (m+1)) (k : Fin n) (hk : k ∉ near m j) :
      |U p.1 p.2 k j| ≤ leakage := by
    let r : Fin n := ⟨cutPos (m+1), (hCutRoom _ (by omega)).trans_lt target.isLt⟩
    let l : Fin n := ⟨cutPos (m+1) - (speedRadius+1), (Nat.sub_le _ _).trans_lt r.isLt⟩
    have hr : r ∈ Icc source target := ⟨hCutGe _, hCutRoom _ (by omega)⟩
    have hLL : source ≤ l := by
      change source.val ≤ cutPos (m+1) - (speedRadius+1)
      rw [hStepEq]
      have h := hCutGe m
      omega
    have hlr : l ≤ r := Nat.sub_le _ _
    have hl : l ∈ Icc source target := ⟨hLL, hlr.trans hr.2⟩
    have hDist : speedRadius < Nat.dist l.val r.val := by
      rw [Nat.dist_eq_sub_of_le hlr]
      have h := hCutGe m
      change speedRadius < cutPos (m+1) - (cutPos (m+1) - (speedRadius+1))
      rw [hStepEq]
      omega
    have hk' : k ≤ l := by
      have h : ¬ cutPos (m+1) - speedRadius ≤ k.val := by simpa [near] using hk
      change k.val ≤ cutPos (m+1) - (speedRadius+1)
      omega
    exact hSpeed p hp l hl r hr hlr hDist k j hk' (Finset.mem_filter.mp hj).2
  have hRSmall (m : ℕ) (hm : m < steps) (u : ℝ) (hu : u ∈ Icc a b)
      (j : Fin n) (_ : j ∈ far (m+1)) (k : Fin n) (hk : k ∈ near m j) (i : Fin n) (hi : i ∉ far m) :
      |shortRangeGeneratorMatrix (tail u) i k| ≤ gap := by
    let l : Fin n := ⟨cutPos m, (hCutRoom _ hm.le).trans_lt target.isLt⟩
    let r : Fin n := ⟨cutPos (m+1) - speedRadius,
      (Nat.sub_le _ _).trans_lt ((hCutRoom _ (by omega)).trans_lt target.isLt)⟩
    have hLR : l < r := by change cutPos m < cutPos (m+1) - speedRadius; rw [hNearWidth]; omega
    have hL : l ∈ Icc source target := ⟨hCutGe _, hCutRoom _ hm.le⟩
    have hR : r ∈ Icc source target := ⟨hL.1.trans hLR.le,
      (Nat.sub_le _ _).trans (hCutRoom _ (by omega))⟩
    have hLeft : i ≤ l := by
      have h : ¬ cutPos m ≤ i.val := by simpa [far] using hi
      exact (lt_of_not_ge h).le
    have hRight : r ≤ k := (Finset.mem_filter.mp hk).2
    have hDist : Nat.dist l.val r.val = step - speedRadius := by
      rw [Nat.dist_eq_sub_of_le hLR.le]
      change cutPos (m+1) - speedRadius - cutPos m = _
      rw [hNearWidth]
      omega
    have hOff : i ≠ k := (hLeft.trans_lt (hLR.trans_le hRight)).ne
    rw [shortRangeGeneratorMatrix_apply_of_ne _ hOff, abs_of_nonneg (hTailNonneg u hu i k)]
    exact hCrossRate u hu l hL r hR hLR hDist i k hLeft hRight
  exact hU.abs_entry_le_of_duhamel_cuts hV hCut hTail hCutSym hTailSym hCutNonneg hTailNonneg
    hTailMass hLeakage hGap hTailNorm source target far near steps hTarget hStart hUSmall hRSmall hst

end LevyProbe
