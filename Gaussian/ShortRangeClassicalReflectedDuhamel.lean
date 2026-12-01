module

public import Gaussian.ShortRangeClassicalDuhamelCorridor
public import Gaussian.ShortRangeReflectedDuhamel

/-! Reflecting the wider classical bulk comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped Matrix

namespace LevyProbe

/-- `universalityperturbation2`: the directional Duhamel comparison
uses the same constants after reflecting a classically rigid bulk. -/
theorem ShortRangeKernelOn.abs_entry_le_of_classical_reflected_duhamel_corridor {n : ℕ} {a b : ℝ}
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
    (reference : ℝ → Fin n → ℝ) {mesh rigidity scale tailMass leakage : ℝ} (hMesh : 0 < mesh)
    (hScale : 0 ≤ scale) (hTailMass : 0 ≤ tailMass) (hLeakage : 0 ≤ leakage)
    (hSeparation : 4 * rigidity ≤ mesh * ((step - speedRadius : ℕ) : ℝ))
    (hRigid : ∀ t ∈ Icc a b, ∀ i ∈ Icc target source,
      |z t i - reference t i| ≤ rigidity)
    (hSpacing : ∀ t ∈ Icc a b, ∀ l ∈ Icc target source, ∀ r ∈ Icc target source,
      mesh * (Nat.dist l.val r.val : ℝ) ≤ |reference t l - reference t r|)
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
  let reference' (u : ℝ) (i : Fin n) := -reference u i.rev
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
      |z' u i - reference' u i| ≤ rigidity := by
    simpa only [z', reference', neg_sub_neg, abs_sub_comm] using hRigid u hu i.rev (hWindow i hi)
  have hSpacing' (u : ℝ) (hu : u ∈ Icc a b) (l : Fin n) (hl : l ∈ Icc source.rev target.rev)
      (r : Fin n) (hr : r ∈ Icc source.rev target.rev) :
      mesh*(Nat.dist l.val r.val : ℝ) ≤ |reference' u l - reference' u r| := by
    simpa only [reference', neg_sub_neg, abs_sub_comm, nat_dist_fin_rev] using
      hSpacing u hu l.rev (hWindow l hl) r.rev (hWindow r hr)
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
  have h := (hU.relabel Fin.revPerm).abs_entry_le_of_classical_bulk_corridor (hV.relabel Fin.revPerm)
    (fun i j => hCut i.rev j.rev) (fun i j => hTail i.rev j.rev)
    (fun u hu i j => hCutSym u hu i.rev j.rev) (fun u hu i j => hTailSym u hu i.rev j.rev)
    (fun u hu i j => hCutNonneg u hu i.rev j.rev) (fun u hu i j => hTailNonneg u hu i.rev j.rev)
    source.rev target.rev steps step speedRadius hStep hRoom' z' (fun u hu => strictMono_neg_fin_rev (hMono u hu))
    reference' hMesh hScale hTailMass hLeakage hSeparation hRigid' hSpacing' hTail' hNorm' hSpeed' hst
  simpa only [Fin.revPerm_apply, Fin.rev_rev] using h

end LevyProbe
