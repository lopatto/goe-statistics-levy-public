module

public import Gaussian.DysonCommonSignal
public import Gaussian.ShortRangeKernel
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The two-time kernel for the deterministic difference of same-signal Dyson paths. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators Matrix

namespace LevyProbe

private theorem continuousOn_dysonComparisonRate {n : ℕ} {T : ℝ} {B x y : ℝ → Fin n → ℝ}
    (hx : DysonPathOn T B x) (hy : DysonPathOn T B y) (i j : Fin n) :
    ContinuousOn (fun t => dysonComparisonRate (x t) (y t) i j) (Icc 0 T) := by
  by_cases hij : i = j
  · subst j
    simpa only [dysonComparisonRate, sub_self, mul_zero, inv_zero] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 T))
  · have hX (k : Fin n) : ContinuousOn (fun t => x t k) (Icc 0 T) :=
      (continuous_apply k).comp_continuousOn hx.continuousOn
    have hY (k : Fin n) : ContinuousOn (fun t => y t k) (Icc 0 T) :=
      (continuous_apply k).comp_continuousOn hy.continuousOn
    apply ContinuousOn.const_mul
    refine (((hX i).sub (hX j)).mul ((hY i).sub (hY j))).inv₀ fun t ht => ?_
    exact mul_ne_zero (sub_ne_zero.mpr fun h => hij ((hx.strictMono t ht).injective h))
      (sub_ne_zero.mpr fun h => hij ((hy.strictMono t ht).injective h))

/-- `universalityperturbation2`: the same-signal Dyson difference is exactly propagated
by the finite kernel with the comparison rates of LSY (2.38), including at the endpoints. -/
theorem DysonPathOn.exists_shortRangeKernel_difference {n : ℕ} {T : ℝ}
    {B x y : ℝ → Fin n → ℝ} (hT : 0 ≤ T)
    (hx : DysonPathOn T B x) (hy : DysonPathOn T B y) :
    ∃ U : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ,
      ShortRangeKernelOn (fun t => dysonComparisonRate (x t) (y t)) 0 T U ∧
      ∀ t ∈ Icc 0 T, x t - y t = (U 0 t).mulVec (x 0 - y 0) := by
  let rate (t : ℝ) := dysonComparisonRate (x t) (y t)
  obtain ⟨U, hU⟩ := exists_shortRangeKernelOn (continuousOn_dysonComparisonRate hx hy)
  refine ⟨U, hU, ?_⟩
  let d (t : ℝ) := x t - y t
  let w (t : ℝ) := (U 0 t).mulVec (d 0)
  let f (t : ℝ) := d t - w t
  let E (t : ℝ) := ∑ i, (f t i)^2
  have hzero : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hd : ShortRangeSolutionOn rate d (Ioo 0 T) := by
    intro u hu
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact (hx.hasDerivAt_sub hy hu i).hasDerivWithinAt
  have hw : ShortRangeSolutionOn rate w (Icc 0 T) := hU.solution_mulVec hzero (d 0)
  have hf : ShortRangeSolutionOn rate f (Ioo 0 T) :=
    hd.sub (fun t ht => (hw t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self)
  have hSym (u : ℝ) (i j : Fin n) : rate u i j = rate u j i :=
    dysonComparisonRate_comm (x u) (y u) i j
  have hNonneg (u : ℝ) (hu : u ∈ Icc 0 T) (i j : Fin n) : 0 ≤ rate u i j :=
    dysonComparisonRate_nonneg (hx.strictMono u hu).monotone (hy.strictMono u hu).monotone i j
  have hfCont : ContinuousOn f (Icc 0 T) :=
    (hx.continuousOn.sub hy.continuousOn).sub hw.continuousOn
  have hECont : ContinuousOn E (Icc 0 T) := continuousOn_finsetSum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn hfCont).pow 2
  have hAnti : AntitoneOn E (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hECont
    · rw [interior_Icc]
      exact fun t ht => hf.hasDerivWithinAt_energy ht (hSym t)
    · intro u hu
      rw [neg_nonpos]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hNonneg u (interior_subset hu) i j) (sq_nonneg _)
  have hW0 : w 0 = d 0 := by dsimp [w]; rw [hU.initial 0 hzero, Matrix.one_mulVec]
  have hE0 : E 0 = 0 := by simp [E, f, hW0]
  intro t ht
  have hEt : E t ≤ 0 := (hAnti hzero ht ht.1).trans_eq hE0
  funext i
  have hSq : (f t i)^2 ≤ E t :=
    Finset.single_le_sum (f := fun j => (f t j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have he : f t i = 0 := by nlinarith only [hSq.trans hEt]
  exact sub_eq_zero.mp he

end LevyProbe
