module

public import Gaussian.ShortRangeDuhamelAnchorCuts
public import Gaussian.ShortRangeClassicalGapCorridor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Duhamel decay in the wider regular bulk with nonflat classical locations. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped Matrix

namespace LevyProbe

/-- `universalityperturbation2`: the finite-speed Duhamel estimate
only uses local rigidity around classical positions and a lower spacing
bound for those positions. It applies in the wider bulk of LSY v4
(4.52)–(4.54), where the profile need not be flat. -/
theorem ShortRangeKernelOn.abs_entry_le_of_classical_bulk_corridor {n : ℕ} {a b : ℝ}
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
    (reference : ℝ → Fin n → ℝ) {mesh rigidity scale tailMass leakage : ℝ} (hMesh : 0 < mesh)
    (hScale : 0 ≤ scale) (hTailMass : 0 ≤ tailMass) (hLeakage : 0 ≤ leakage)
    (hSeparation : 4 * rigidity ≤ mesh * ((step - speedRadius : ℕ) : ℝ))
    (hRigid : ∀ t ∈ Icc a b, ∀ i ∈ Icc source target,
      |z t i - reference t i| ≤ rigidity)
    (hSpacing : ∀ t ∈ Icc a b, ∀ l ∈ Icc source target, ∀ r ∈ Icc source target,
      mesh * (Nat.dist l.val r.val : ℝ) ≤ |reference t l - reference t r|)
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
  let gap := scale * (4 / mesh^2) * (((step - speedRadius : ℕ) : ℝ)^2)⁻¹
  have hGap : 0 ≤ gap := by dsimp only [gap]; positivity
  refine hU.abs_entry_le_of_anchor_rate_corridor hV hCut hTail hCutSym hTailSym hCutNonneg hTailNonneg
    source target steps step speedRadius hStep hRoom hTailMass hLeakage hGap hTailNorm ?_ hSpeed hst
  intro u hu l hl r hr hlr hd i j hi hj
  have hSep : 4*rigidity ≤ mesh*(Nat.dist l.val r.val : ℝ) := by rwa [hd]
  have h := inv_sq_gap_le_of_classical_rigidity_corridor (z u) (reference u) (hMono u hu)
    hMesh hi hj hlr (hRigid u hu l hl) (hRigid u hu r hr) (hSpacing u hu l hl r hr) hSep
  have hij : i ≠ j := (hi.trans_lt (hlr.trans_le hj)).ne
  exact (hTailBound u hu i j hij).trans ((mul_le_mul_of_nonneg_left (hd ▸ h) hScale).trans_eq (by unfold gap; ring))

end LevyProbe
