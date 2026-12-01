module

public import Gaussian.ShortRangeDuhamel
public import Gaussian.ShortRangeMatrixBounds
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint time continuity of the finite transition kernel on the time triangle. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix NNReal

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

private theorem abs_shortRangeGenerator_le_of_unit_bound (rate : ι → ι → ℝ) (f : ι → ℝ)
    (hRate : ∀ i j, 0 ≤ rate i j) (hF : ∀ i, f i ∈ Icc (0 : ℝ) 1) (i : ι) :
    |shortRangeGenerator rate f i| ≤ ∑ j, rate i j := by
  unfold shortRangeGenerator
  have hTerm (j : ι) : |rate i j * (f j - f i)| ≤ rate i j := by
    have hAbs : |f j - f i| ≤ 1 := abs_le.mpr ⟨by linarith only [(hF j).1, (hF i).2],
      by linarith only [(hF j).2, (hF i).1]⟩
    rw [abs_mul, abs_of_nonneg (hRate i j)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hAbs (hRate i j)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hTerm j)

variable [DecidableEq ι]

private theorem ShortRangeKernelOn.entry_mem_Icc {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    {U : ℝ → ℝ → Matrix ι ι ℝ} (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (i j : ι) : U s t i j ∈ Icc (0 : ℝ) 1 := by
  have h := hU.nonneg hSym hRate hs ht i j
  exact ⟨h, (abs_of_nonneg h) ▸ (hU.absSumBound hSym hRate hs ht).entry i j⟩

/-- `universalityperturbation2`: the finite kernel is Lipschitz in both
time variables on the ordered time triangle, with the instantaneous
jump-mass upper bound in either variable. -/
theorem ShortRangeKernelOn.abs_sub_le_of_rate_mass {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    {U : ℝ → ℝ → Matrix ι ι ℝ} (hU : ShortRangeKernelOn rate a b U)
    (hCont : ∀ i j, ContinuousOn (fun t => rate t i j) (Icc a b))
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {Λ : ℝ} (hMass : ∀ t ∈ Icc a b, ∀ i, (∑ j, rate t i j) ≤ Λ)
    {s s' t t' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b)
    (ht : t ∈ Icc s b) (ht' : t' ∈ Icc s' b) (i j : ι) :
    |U s t i j - U s' t' i j| ≤ Λ * (|s - s'| + |t - t'|) := by
  have hEnd (s : ℝ) (hs : s ∈ Icc a b) {v w : ℝ} (hv : v ∈ Icc s b) (hw : w ∈ Icc s b) :
      |U s w i j - U s v i j| ≤ Λ * |w - v| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => U s t i j) (f' := fun t => shortRangeGenerator (rate t) (fun k => U s t k j) i)
      (C := Λ) (fun t ht => hasDerivWithinAt_pi.mp (hU.solution s hs j t ht) i) (fun t ht => by
        rw [Real.norm_eq_abs]
        have ht' := Icc_subset_Icc_left hs.1 ht
        exact (abs_shortRangeGenerator_le_of_unit_bound _ _ (hRate t ht')
          (fun k => hU.entry_mem_Icc hSym hRate hs ht k j) i).trans (hMass t ht' i))
      (convex_Icc s b) hv hw
    simpa only [Real.norm_eq_abs] using h
  have hStart (t : ℝ) (ht : t ∈ Icc a b) {v w : ℝ} (hv : v ∈ Icc a t) (hw : w ∈ Icc a t) :
      |U w t i j - U v t i j| ≤ Λ * |w - v| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => U s t i j) (f' := fun s => -shortRangeGenerator (rate s) (fun k => U s t i k) j)
      (C := Λ) (fun s hs => hU.hasDerivWithinAt_start hCont hSym ht i j hs) (fun s hs => by
        rw [Real.norm_eq_abs, abs_neg]
        have hs' := Icc_subset_Icc_right ht.2 hs
        exact (abs_shortRangeGenerator_le_of_unit_bound _ _ (hRate s hs')
          (fun k => hU.entry_mem_Icc hSym hRate hs' ⟨hs.2, ht.2⟩ i k) j).trans (hMass s hs' j))
      (convex_Icc a t) hv hw
    simpa only [Real.norm_eq_abs] using h
  let T := max t t'
  have haT : a ≤ T := (hs.1.trans ht.1).trans (le_max_left _ _)
  have hTb : T ≤ b := max_le ht.2 ht'.2
  have hsT : s ≤ T := ht.1.trans (le_max_left _ _)
  have hsT' : s' ≤ T := ht'.1.trans (le_max_right _ _)
  have h₁ := hEnd s hs ⟨hsT, hTb⟩ ht
  have h₂ := hStart T ⟨haT, hTb⟩ ⟨hs'.1, hsT'⟩ ⟨hs.1, hsT⟩
  have h₃ := hEnd s' hs' ht' ⟨hsT', hTb⟩
  have hTime : |t - T| + |T - t'| = |t - t'| := by
    rcases le_total t t' with ht | ht
    · simp [T, max_eq_right ht]
    · simp [T, max_eq_left ht]
  refine (abs_sub_le (U s t i j) (U s T i j) (U s' t' i j)).trans ?_
  refine (add_le_add h₁ ((abs_sub_le (U s T i j) (U s' T i j) (U s' t' i j)).trans
    (add_le_add h₂ h₃))).trans ?_
  rw [show |s - s'| + |t - t'| = |t - T| + (|s - s'| + |T - t'|) by linarith only [hTime]]
  ring_nf
  exact le_rfl

/-- `universalityperturbation2`: the two-time entries are jointly
continuous on their time triangle, as required for nested Duhamel
integration. -/
theorem ShortRangeKernelOn.continuousOn_uncurry {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    {U : ℝ → ℝ → Matrix ι ι ℝ} (hU : ShortRangeKernelOn rate a b U)
    (hCont : ∀ i j, ContinuousOn (fun t => rate t i j) (Icc a b))
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {Λ : ℝ} (hMass : ∀ t ∈ Icc a b, ∀ i, (∑ j, rate t i j) ≤ Λ) (i j : ι) :
    ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 i j)
      {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b} := by
  let T : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}
  let f (p : ℝ × ℝ) := U p.1 p.2 i j
  let L := Real.toNNReal (2 * Λ)
  have hLip : LipschitzOnWith L f T := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p hp q hq
    have hp₁ : p.1 ∈ Icc a b := ⟨hp.1, hp.2.1.trans hp.2.2⟩
    have hq₁ : q.1 ∈ Icc a b := ⟨hq.1, hq.2.1.trans hq.2.2⟩
    have hΛ : 0 ≤ Λ := (Finset.sum_nonneg fun k _ => hRate p.1 hp₁ i k).trans (hMass p.1 hp₁ i)
    have hL : (L : ℝ) = 2 * Λ := Real.coe_toNNReal _ (by positivity)
    have h₁ : |p.1 - q.1| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]
      exact le_max_left _ _
    have h₂ : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]
      exact le_max_right _ _
    rw [hL, Real.dist_eq]
    calc
      _ ≤ Λ * (|p.1 - q.1| + |p.2 - q.2|) := hU.abs_sub_le_of_rate_mass hCont hSym hRate hMass
        hp₁ hq₁ ⟨hp.2.1, hp.2.2⟩ ⟨hq.2.1, hq.2.2⟩ i j
      _ ≤ Λ * (dist p q + dist p q) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hΛ
      _ = _ := by ring
  exact hLip.continuousOn

end LevyProbe
