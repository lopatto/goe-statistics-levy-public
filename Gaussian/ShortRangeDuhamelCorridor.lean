module

public import Gaussian.ShortRangeKernelDuhamelTail
public import Gaussian.ShortRangeRigidityCorridor
import Gaussian.ShortRangeClassicalDuhamelCorridor

/-! Bulk label corridors for the far-entry Duhamel comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix

namespace LevyProbe

/-- `universalityperturbation2`: finite speed across interior corridors
and rigidity at their endpoints produce the long-range Duhamel bound,
with the omitted rate controlled at all possible crossing endpoints.
The spacing `step` is the separation of the successive LSY v4 cuts in
(4.63). The actual cutoff generator and rates need only be continuous
and symmetric on the indicated time window. -/
theorem ShortRangeKernelOn.abs_entry_le_of_bulk_corridor {n : ℕ} {a b : ℝ}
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
    (z : ℝ → Fin n → ℝ) (hMono : ∀ t ∈ Icc a b, StrictMono (z t))
    (left : ℝ) {mesh rigidity scale tailMass leakage : ℝ} (hMesh : 0 < mesh)
    (hScale : 0 ≤ scale) (hTailMass : 0 ≤ tailMass) (hLeakage : 0 ≤ leakage)
    (hSeparation : 4 * rigidity ≤ mesh * ((step - speedRadius : ℕ) : ℝ))
    (hRigid : ∀ t ∈ Icc a b, ∀ i ∈ Icc source target,
      |z t i - flatParticleGrid left mesh i| ≤ rigidity)
    (hTailBound : ∀ t ∈ Icc a b, ∀ i j, i ≠ j →
      tail t i j ≤ scale * ((z t i - z t j)^2)⁻¹)
    (hTailNorm : ∀ t ∈ Icc a b, MatrixAbsSumBound (shortRangeGeneratorMatrix (tail t)) tailMass)
    (hSpeed : ∀ p ∈ shortRangeTimeTriangle a b, ∀ l ∈ Icc source target, ∀ r ∈ Icc source target,
      l ≤ r → speedRadius < Nat.dist l.val r.val → ∀ i j, i ≤ l → r ≤ j →
      |U p.1 p.2 i j| ≤ leakage)
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b) :
    let gap := scale * (4 / mesh^2) * (((step - speedRadius : ℕ) : ℝ)^2)⁻¹
    |V s t source target| ≤ (leakage + (leakage * tailMass + gap) * (t-s)) * Real.exp (tailMass * (t-s)) +
      (tailMass * (t-s))^(steps+1) / ((steps+1).factorial : ℝ) := by
  exact hU.abs_entry_le_of_classical_bulk_corridor hV hCut hTail hCutSym hTailSym hCutNonneg hTailNonneg
    source target steps step speedRadius hStep hRoom z hMono (fun _ => flatParticleGrid left mesh)
    hMesh hScale hTailMass hLeakage hSeparation hRigid
    (fun _ _ l _ r _ => (abs_flatParticleGrid_sub left mesh hMesh.le l r).ge)
    hTailBound hTailNorm hSpeed hst

end LevyProbe
