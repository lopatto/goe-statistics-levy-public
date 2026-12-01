module

public import Gaussian.ShortRangeDuhamelSum
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-! The time-integrated Duhamel tail estimate for actual finite short-range kernels. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

private theorem exists_shortRange_rate_mass_bound {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    (hCont : ∀ i j, ContinuousOn (fun u => rate u i j) (Icc a b)) :
    ∃ L : ℝ, ∀ u ∈ Icc a b, ∀ i, (∑ j, rate u i j) ≤ L := by
  have hSum (i : ι) : ContinuousOn (fun u => ∑ j, rate u i j) (Icc a b) :=
    continuousOn_finsetSum _ fun j _ => hCont i j
  choose m hm using fun i => isCompact_Icc.exists_bound_of_continuousOn (hSum i)
  refine ⟨∑ i, max 0 (m i), fun u hu i => ?_⟩
  have hOne := ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hm i u hu)).trans
    (le_max_right (0 : ℝ) (m i))
  exact hOne.trans (Finset.single_le_sum (f := fun i => max 0 (m i))
    (fun i _ => le_max_left _ _) (Finset.mem_univ i))

variable [DecidableEq ι]

private theorem continuousOn_shortRangeGeneratorMatrix {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    (hCont : ∀ i j, ContinuousOn (fun u => rate u i j) (Icc a b)) (i j : ι) :
    ContinuousOn (fun u => shortRangeGeneratorMatrix (rate u) i j) (Icc a b) := by
  by_cases h : i = j
  · subst j
    refine ((hCont i i).sub (continuousOn_finsetSum Finset.univ fun k _ => hCont i k)).congr ?_
    intro u _
    simp [shortRangeGeneratorMatrix]
  · simpa [shortRangeGeneratorMatrix, h] using hCont i j

/-- `universalityperturbation2`: for short-range generators with a
further truncation, crossing-cut estimates for the shorter transition
and discarded rates yield the off-diagonal bound for the longer
transition. This is the deterministic conclusion of LSY v4 Lemma 4.4. -/
theorem ShortRangeKernelOn.abs_entry_le_of_duhamel_cuts {a b : ℝ}
    {cut tail : ℝ → ι → ι → ℝ} {U V : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn cut a b U)
    (hV : ShortRangeKernelOn (fun u i j => cut u i j + tail u i j) a b V)
    (hCut : ∀ i j, ContinuousOn (fun u => cut u i j) (Icc a b))
    (hTail : ∀ i j, ContinuousOn (fun u => tail u i j) (Icc a b))
    (hCutSym : ∀ u ∈ Icc a b, ∀ i j, cut u i j = cut u j i)
    (hTailSym : ∀ u ∈ Icc a b, ∀ i j, tail u i j = tail u j i)
    (hCutNonneg : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ cut u i j)
    (hTailNonneg : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ tail u i j)
    {r leakage gap : ℝ} (hr : 0 ≤ r) (hLeakage : 0 ≤ leakage) (hGap : 0 ≤ gap)
    (hTailMass : ∀ u ∈ Icc a b, MatrixAbsSumBound (shortRangeGeneratorMatrix (tail u)) r)
    (i j : ι) (far : ℕ → Finset ι) (near : ℕ → ι → Finset ι) (M : ℕ)
    (hj : ∀ n ≤ M, j ∈ far n)
    (hStart : ∀ p ∈ shortRangeTimeTriangle a b, ∀ k ∈ far 0, |U p.1 p.2 i k| ≤ leakage)
    (hUSmall : ∀ n < M, ∀ p ∈ shortRangeTimeTriangle a b, ∀ k ∈ far (n+1),
      ∀ l ∉ near n k, |U p.1 p.2 l k| ≤ leakage)
    (hRSmall : ∀ n < M, ∀ u ∈ Icc a b, ∀ k ∈ far (n+1),
      ∀ l ∈ near n k, ∀ m ∉ far n, |shortRangeGeneratorMatrix (tail u) m l| ≤ gap)
    {s t : ℝ} (hst : (s,t) ∈ shortRangeTimeTriangle a b) :
    |V s t i j| ≤ (leakage + (leakage * r + gap) * (t-s)) * Real.exp (r * (t-s)) +
      (r*(t-s))^(M+1) / ((M+1).factorial : ℝ) := by
  let rate (u : ℝ) (i j : ι) := cut u i j + tail u i j
  have hRate (i j : ι) : ContinuousOn (fun u => rate u i j) (Icc a b) := (hCut i j).add (hTail i j)
  have hSym (u : ℝ) (hu : u ∈ Icc a b) (i j : ι) : rate u i j = rate u j i :=
    congrArg₂ (· + ·) (hCutSym u hu i j) (hTailSym u hu i j)
  have hNonneg (u : ℝ) (hu : u ∈ Icc a b) (i j : ι) : 0 ≤ rate u i j :=
    add_nonneg (hCutNonneg u hu i j) (hTailNonneg u hu i j)
  obtain ⟨Lu, hLu⟩ := exists_shortRange_rate_mass_bound hCut
  obtain ⟨Lv, hLv⟩ := exists_shortRange_rate_mass_bound hRate
  have hContU (i j : ι) := hU.continuousOn_uncurry hCut hCutSym hCutNonneg hLu i j
  have hContV (i j : ι) := hV.continuousOn_uncurry hRate hSym hNonneg hLv i j
  have hContR (i j : ι) := continuousOn_shortRangeGeneratorMatrix hTail i j
  have hUMass (p : ℝ × ℝ) (hp : p ∈ shortRangeTimeTriangle a b) := hU.absSumBound hCutSym hCutNonneg
    (s := p.1) (t := p.2) ⟨hp.1, hp.2.1.trans hp.2.2⟩ ⟨hp.2.1, hp.2.2⟩
  have hVMass (p : ℝ × ℝ) (hp : p ∈ shortRangeTimeTriangle a b) := hV.absSumBound hSym hNonneg
    (s := p.1) (t := p.2) ⟨hp.1, hp.2.1.trans hp.2.2⟩ ⟨hp.2.1, hp.2.2⟩
  exact abs_shortRangeKernel_entry_le_of_duhamel_cuts hContR hContU hContV
    (fun p hp => hU.duhamel_matrix hV hCut hTail hSym hp) hr hLeakage hGap hTailMass hUMass hVMass
    i j far near M hj hStart hUSmall hRSmall hst

end LevyProbe
