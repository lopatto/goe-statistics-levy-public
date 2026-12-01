module

public import Gaussian.ShortRangeFlow
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The two-time stochastic evolution kernel of the finite short-range equation. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

private theorem shortRangeGenerator_linearCombination {κ : Type*} [Fintype κ]
    (rate : ι → ι → ℝ) (c : κ → ℝ) (v : κ → ι → ℝ) (i : ι) :
    shortRangeGenerator rate (fun k => ∑ j, c j * v j k) i =
      ∑ j, c j * shortRangeGenerator rate (v j) i := by
  unfold shortRangeGenerator
  calc
    _ = ∑ k, ∑ j, c j * (rate i k * (v j k - v j i)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_comm

private theorem ShortRangeSolutionOn.linearCombination {κ : Type*} [Fintype κ]
    {rate : ℝ → ι → ι → ℝ} {f : κ → ℝ → ι → ℝ} {s : Set ℝ}
    (hf : ∀ j, ShortRangeSolutionOn rate (f j) s) (c : κ → ℝ) :
    ShortRangeSolutionOn rate (fun t i => ∑ j, c j * f j t i) s := by
  intro t ht
  apply hasDerivWithinAt_pi.mpr
  intro i
  rw [shortRangeGenerator_linearCombination]
  exact HasDerivWithinAt.fun_sum fun j _ =>
    (hasDerivWithinAt_pi.mp (hf j t ht) i).const_mul (c j)

private theorem ShortRangeSolutionOn.mono {rate : ℝ → ι → ι → ℝ}
    {f : ℝ → ι → ℝ} {s s' : Set ℝ} (hf : ShortRangeSolutionOn rate f s)
    (h : s' ⊆ s) : ShortRangeSolutionOn rate f s' :=
  fun t ht => (hf t (h ht)).mono h

private theorem shortRangeSolutionOn_const {rate : ℝ → ι → ι → ℝ}
    {s : Set ℝ} (c : ℝ) : ShortRangeSolutionOn rate (fun _ _ => c) s := by
  intro t _
  have hzero : shortRangeGenerator (rate t) (fun _ => c) = 0 := by
    ext i
    simp [shortRangeGenerator]
  rw [hzero]
  exact (hasDerivAt_const t (fun _ : ι => c)).hasDerivWithinAt

variable [DecidableEq ι]

/-- `universalityperturbation2`: the kernel (U(s,t)), represented by solutions
from the coordinate basis at each start time in ([a,b]). -/
structure ShortRangeKernelOn (rate : ℝ → ι → ι → ℝ) (a b : ℝ)
    (U : ℝ → ℝ → Matrix ι ι ℝ) : Prop where
  initial : ∀ s ∈ Icc a b, U s s = 1
  solution (s : ℝ) (hs : s ∈ Icc a b) (j : ι) :
    ShortRangeSolutionOn rate (fun t i => U s t i j) (Icc s b)

/-- `universalityperturbation2`: the finite short-range kernel exists over
any compact interval with continuous edge rates. -/
theorem exists_shortRangeKernelOn {rate : ℝ → ι → ι → ℝ} {a b : ℝ}
    (hCont : ∀ i j, ContinuousOn (fun t => rate t i j) (Icc a b)) :
    ∃ U : ℝ → ℝ → Matrix ι ι ℝ, ShortRangeKernelOn rate a b U := by
  classical
  have hcol (s : ℝ) (j : ι) :
      ∃ f : ℝ → ι → ℝ, ∀ _hs : s ∈ Icc a b,
        f s = (fun i => (1 : Matrix ι ι ℝ) i j) ∧ ShortRangeSolutionOn rate f (Icc s b) := by
    by_cases hs : s ∈ Icc a b
    · obtain ⟨f, hf⟩ := exists_shortRangeSolutionOn hs.2
        (fun i k => (hCont i k).mono (Icc_subset_Icc_left hs.1))
        (fun i => (1 : Matrix ι ι ℝ) i j)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => False.elim (hs h)⟩
  choose F hF using hcol
  let U (s t : ℝ) : Matrix ι ι ℝ := fun i j => F s j t i
  refine ⟨U, ⟨?_, ?_⟩⟩
  · intro s hs
    ext i j
    exact congrFun (hF s j hs).1 i
  · intro s hs j
    exact (hF s j hs).2

variable {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}

theorem ShortRangeKernelOn.solution_mulVec (hU : ShortRangeKernelOn rate a b U)
    {s : ℝ} (hs : s ∈ Icc a b) (v : ι → ℝ) :
    ShortRangeSolutionOn rate (fun t => (U s t).mulVec v) (Icc s b) := by
  have h := ShortRangeSolutionOn.linearCombination (hU.solution s hs) v
  have hEq : (fun t => (U s t).mulVec v) = fun t i => ∑ j, v j * U s t i j := by
    funext t i
    simp only [Matrix.mulVec, dotProduct, mul_comm]
  rwa [hEq]

/-- `universalityperturbation2`: the short-range kernel is entrywise
nonnegative for symmetric nonnegative rates. -/
theorem ShortRangeKernelOn.nonneg (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (i j : ι) :
    0 ≤ U s t i j := by
  apply (hU.solution s hs j).nonneg_at hs.2
    (fun u hu => hSym u (Icc_subset_Icc_left hs.1 hu))
    (fun u hu => hRate u (Icc_subset_Icc_left hs.1 hu)) _ ht i
  intro k
  rw [hU.initial s hs]
  simp [Matrix.one_apply, apply_ite]

/-- `universalityperturbation2`: each column of the short-range kernel
has mass one. -/
theorem ShortRangeKernelOn.sum_column (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (j : ι) :
    (∑ i, U s t i j) = 1 := by
  have h := (hU.solution s hs j).sum_eq_sum_left hs.2
    (fun u hu => hSym u (Icc_subset_Icc_left hs.1 hu)) ht
  simpa [hU.initial s hs, Matrix.one_apply] using h

/-- `universalityperturbation2`: the kernel preserves constant data,
so each row also has mass one. -/
theorem ShortRangeKernelOn.sum_row (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (i : ι) :
    (∑ j, U s t i j) = 1 := by
  let v : ι → ℝ := fun _ => 1
  have hInit : (U s s).mulVec v = v := by rw [hU.initial s hs, Matrix.one_mulVec]
  have h := (hU.solution_mulVec hs v).eqOn_of_eq_left hs.2 (shortRangeSolutionOn_const 1)
    (fun u hu => hSym u (Icc_subset_Icc_left hs.1 hu))
    (fun u hu => hRate u (Icc_subset_Icc_left hs.1 hu)) hInit ht
  simpa [Matrix.mulVec, dotProduct, v] using congrFun h i

/-- `universalityperturbation2`: the time-ordered kernel composes by matrix
multiplication, with the later transition acting on the left. -/
theorem ShortRangeKernelOn.comp (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    {s r t : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc s b) (ht : t ∈ Icc r b) :
    U r t * U s r = U s t := by
  have hr' : r ∈ Icc a b := Icc_subset_Icc_left hs.1 hr
  ext i j
  let v (k : ι) := U s r k j
  have hInit : (U r r).mulVec v = v := by rw [hU.initial r hr', Matrix.one_mulVec]
  have h := (hU.solution_mulVec hr' v).eqOn_of_eq_left hr.2
    ((hU.solution s hs j).mono (Icc_subset_Icc_left hr.1))
    (fun u hu => hSym u (Icc_subset_Icc_left hr'.1 hu))
    (fun u hu => hRate u (Icc_subset_Icc_left hr'.1 hu)) hInit ht
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, v] using congrFun h i

end LevyProbe
