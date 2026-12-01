module

public import Gaussian.ShortRangeReflectedMask
public import Gaussian.ShortRangeDuhamelCorridor
import Mathlib.Tactic.LinearCombination

/-! The long-range Duhamel bound for crossings in the reflected orientation. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- A common relabelling preserves the row and column absolute-sum bound. -/
theorem MatrixAbsSumBound.relabel {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {bound : ℝ} (hA : MatrixAbsSumBound A bound) (e : κ ≃ ι) :
    MatrixAbsSumBound (fun i j => A (e i) (e j) : Matrix κ κ ℝ) bound := by
  refine ⟨hA.nonneg, fun i => ?_, fun j => ?_⟩
  · rw [Equiv.sum_comp e (fun j => |A (e i) j|)]
    exact hA.row (e i)
  · rw [Equiv.sum_comp e (fun i => |A i (e j)|)]
    exact hA.column (e j)

theorem shortRangeGeneratorMatrix_relabel {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (rate : ι → ι → ℝ) (e : κ ≃ ι) :
    shortRangeGeneratorMatrix (fun i j => rate (e i) (e j)) =
      (fun i j => shortRangeGeneratorMatrix rate (e i) (e j) : Matrix κ κ ℝ) := by
  ext i j
  simp only [shortRangeGeneratorMatrix, Equiv.apply_eq_iff_eq, Equiv.sum_comp e (rate (e i))]

/-- Reflection sends the flat grid to the flat grid with the corresponding
left endpoint, and preserves the size of each rigidity error. -/
theorem flatParticleGrid_neg_rev {n : ℕ} (left mesh : ℝ) (i : Fin n) :
    flatParticleGrid (-left - ((n-1 : ℕ) : ℝ)*mesh) mesh i = -flatParticleGrid left mesh i.rev := by
  have hNat : i.val + i.rev.val = n-1 := by
    have hi := i.isLt
    simp only [Fin.val_rev]
    omega
  have hReal : (i.val : ℝ) + (i.rev.val : ℝ) = ((n-1 : ℕ) : ℝ) := by exact_mod_cast hNat
  unfold flatParticleGrid
  linear_combination mesh*hReal

/-- `universalityperturbation2`: the finite-speed escalation of LSY
v4 Lemma 4.4 also controls the matrix entry with a right-side row and
left-side column. It has the same gap, row-norm, and remainder constants. -/
theorem ShortRangeKernelOn.abs_entry_le_of_bulk_reflected_duhamel_corridor {n : ℕ} {a b : ℝ}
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
    (hStep : speedRadius < step) (hRoom : target.val + (steps+1)*step ≤ source.val)
    (z : ℝ → Fin n → ℝ) (hMono : ∀ t ∈ Icc a b, StrictMono (z t))
    (left : ℝ) {mesh rigidity scale tailMass leakage : ℝ} (hMesh : 0 < mesh)
    (hScale : 0 ≤ scale) (hTailMass : 0 ≤ tailMass) (hLeakage : 0 ≤ leakage)
    (hSeparation : 4 * rigidity ≤ mesh * ((step - speedRadius : ℕ) : ℝ))
    (hRigid : ∀ t ∈ Icc a b, ∀ i ∈ Icc target source,
      |z t i - flatParticleGrid left mesh i| ≤ rigidity)
    (hTailBound : ∀ t ∈ Icc a b, ∀ i j, i ≠ j →
      tail t i j ≤ scale * ((z t i - z t j)^2)⁻¹)
    (hTailNorm : ∀ t ∈ Icc a b, MatrixAbsSumBound (shortRangeGeneratorMatrix (tail t)) tailMass)
    (hSpeed : ∀ p ∈ shortRangeTimeTriangle a b, ∀ l ∈ Icc target source, ∀ r ∈ Icc target source,
      l ≤ r → speedRadius < Nat.dist l.val r.val → ∀ i j, r ≤ i → j ≤ l →
      |U p.1 p.2 i j| ≤ leakage)
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b) :
    let gap := scale * (4 / mesh^2) * (((step - speedRadius : ℕ) : ℝ)^2)⁻¹
    |V s t source target| ≤ (leakage + (leakage * tailMass + gap) * (t-s)) * Real.exp (tailMass * (t-s)) +
      (tailMass * (t-s))^(steps+1) / ((steps+1).factorial : ℝ) := by
  let z' (u : ℝ) (i : Fin n) := -z u i.rev
  let left' := -left - ((n-1 : ℕ) : ℝ)*mesh
  have hRoom' : source.rev.val + (steps+1)*step ≤ target.rev.val := by
    have h₁ := source.isLt
    have h₂ := target.isLt
    simp only [Fin.val_rev]
    omega
  have hWindow (i : Fin n) (hi : i ∈ Icc source.rev target.rev) : i.rev ∈ Icc target source := by
    refine ⟨?_,?_⟩
    · simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hi.2
    · simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hi.1
  have hRigid' (u : ℝ) (hu : u ∈ Icc a b) (i : Fin n) (hi : i ∈ Icc source.rev target.rev) :
      |z' u i - flatParticleGrid left' mesh i| ≤ rigidity := by
    rw [show left' = -left - ((n-1 : ℕ) : ℝ)*mesh from rfl, flatParticleGrid_neg_rev]
    simpa only [z', neg_sub_neg, abs_sub_comm] using hRigid u hu i.rev (hWindow i hi)
  have hTail' (u : ℝ) (hu : u ∈ Icc a b) (i j : Fin n) (hij : i ≠ j) :
      tail u i.rev j.rev ≤ scale * ((z' u i - z' u j)^2)⁻¹ := by
    simpa only [z', neg_sub_neg, sub_sq_comm] using hTailBound u hu i.rev j.rev (Fin.rev_injective.ne hij)
  have hNorm' (u : ℝ) (hu : u ∈ Icc a b) :
      MatrixAbsSumBound (shortRangeGeneratorMatrix (fun i j : Fin n => tail u i.rev j.rev)) tailMass := by
    change MatrixAbsSumBound (shortRangeGeneratorMatrix (fun i j => tail u (Fin.revPerm i) (Fin.revPerm j))) tailMass
    rw [shortRangeGeneratorMatrix_relabel]
    exact (hTailNorm u hu).relabel Fin.revPerm
  have hSpeed' (p : ℝ×ℝ) (hp : p ∈ shortRangeTimeTriangle a b) (l : Fin n) (hl : l ∈ Icc source.rev target.rev)
      (r : Fin n) (hr : r ∈ Icc source.rev target.rev) (hlr : l ≤ r)
      (hd : speedRadius < Nat.dist l.val r.val) (i j : Fin n) (hi : i ≤ l) (hj : r ≤ j) :
      |U p.1 p.2 i.rev j.rev| ≤ leakage := by
    have hDist : speedRadius < Nat.dist r.rev.val l.rev.val := by
      rw [nat_dist_fin_rev, Nat.dist_comm]
      exact hd
    exact hSpeed p hp r.rev (hWindow r hr) l.rev (hWindow l hl) (Fin.rev_le_rev.mpr hlr) hDist
      i.rev j.rev (Fin.rev_le_rev.mpr hi) (Fin.rev_le_rev.mpr hj)
  have h := (hU.relabel Fin.revPerm).abs_entry_le_of_bulk_corridor (hV.relabel Fin.revPerm)
    (fun i j => hCut i.rev j.rev) (fun i j => hTail i.rev j.rev)
    (fun u hu i j => hCutSym u hu i.rev j.rev) (fun u hu i j => hTailSym u hu i.rev j.rev)
    (fun u hu i j => hCutNonneg u hu i.rev j.rev) (fun u hu i j => hTailNonneg u hu i.rev j.rev)
    source.rev target.rev steps step speedRadius hStep hRoom' z' (fun u hu => strictMono_neg_fin_rev (hMono u hu))
    left' hMesh hScale hTailMass hLeakage hSeparation hRigid' hTail' hNorm' hSpeed' hst
  simpa only [Fin.revPerm_apply, Fin.rev_rev] using h

end LevyProbe
