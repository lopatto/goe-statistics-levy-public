module

public import Gaussian.ShortRangeKernelRateLipschitz
public import Gaussian.ShortRangeDuhamelIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A jointly Borel transition kernel on continuous finite jump-rate paths. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} {a b : ℝ}

/-- A continuous finite rate path on the global time interval. -/
abbrev ShortRangeRatePath (ι : Type*) (a b : ℝ) := C(Icc a b, ι → ι → ℝ)

/-- Rates expressed at real times, using zero outside the declared time interval. -/
def shortRangeRatePathExtend (A : ShortRangeRatePath ι a b) (t : ℝ) : ι → ι → ℝ :=
  if h : t ∈ Icc a b then A ⟨t,h⟩ else 0

theorem shortRangeRatePathExtend_apply (A : ShortRangeRatePath ι a b) {t : ℝ} (ht : t ∈ Icc a b) :
    shortRangeRatePathExtend A t = A ⟨t,ht⟩ := by simp only [shortRangeRatePathExtend, dite_eq_left ht]

theorem continuousOn_shortRangeRatePathExtend (A : ShortRangeRatePath ι a b) (i j : ι) :
    ContinuousOn (fun t => shortRangeRatePathExtend A t i j) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have H : Continuous (fun t : Icc a b => A t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp A.continuous)
  refine H.congr fun t => ?_
  change A t i j = shortRangeRatePathExtend A t.val i j
  rw [shortRangeRatePathExtend_apply A t.property]

variable [Fintype ι]

/-- The kernel produced by the finite linear equation for a continuous rate path. -/
def shortRangeRatePathKernel [DecidableEq ι] (A : ShortRangeRatePath ι a b) : ℝ → ℝ → Matrix ι ι ℝ :=
  (exists_shortRangeKernelOn (continuousOn_shortRangeRatePathExtend A)).choose

theorem shortRangeRatePathKernel_spec [DecidableEq ι] (A : ShortRangeRatePath ι a b) :
    ShortRangeKernelOn (shortRangeRatePathExtend A) a b (shortRangeRatePathKernel A) :=
  (exists_shortRangeKernelOn (continuousOn_shortRangeRatePathExtend A)).choose_spec

/-- The closed set of rate paths giving symmetric, nonnegative generators. -/
def shortRangeRatePathAdmissible (ι : Type*) (a b : ℝ) : Set (ShortRangeRatePath ι a b) :=
  {A | ∀ t i j, A t i j = A t j i ∧ 0 ≤ A t i j}

theorem isClosed_shortRangeRatePathAdmissible (ι : Type*) (a b : ℝ) :
    IsClosed (shortRangeRatePathAdmissible ι a b) := by
  let s (t : Icc a b) (i j : ι) : Set (ShortRangeRatePath ι a b) :=
    {A | A t i j = A t j i} ∩ {A | 0 ≤ A t i j}
  have hS : shortRangeRatePathAdmissible ι a b = ⋂ t, ⋂ i, ⋂ j, s t i j := by
    ext A
    simp only [shortRangeRatePathAdmissible, s, mem_ofPred_eq, mem_iInter, mem_inter_iff]
  have hEval (t : Icc a b) (i j : ι) : Continuous (fun A : ShortRangeRatePath ι a b => A t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_eval_const t))
  rw [hS]
  exact isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun j =>
    (isClosed_eq (hEval t i j) (hEval t j i)).inter (isClosed_le continuous_const (hEval t i j))

theorem isClosed_shortRangeTimeTriangle (a b : ℝ) : IsClosed (shortRangeTimeTriangle a b) :=
  (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const)

private theorem shortRangeRatePathExtend_abs_sub_le (A B : ShortRangeRatePath ι a b)
    {t : ℝ} (ht : t ∈ Icc a b) (i j : ι) :
    |shortRangeRatePathExtend A t i j - shortRangeRatePathExtend B t i j| ≤ ‖A-B‖ := by
  simp only [shortRangeRatePathExtend_apply _ ht, ← Real.norm_eq_abs]
  let x : Icc a b := ⟨t,ht⟩
  change ‖((A-B) x i) j‖ ≤ _
  exact (norm_le_pi_norm ((A-B) x i) j).trans ((norm_le_pi_norm ((A-B) x) i).trans
    ((A-B).norm_coe_le_norm x))

/-- `universalityperturbation2`: kernel entries are jointly continuous
in admissible rates and both ordered times. The rate-path comparison is
uniform in the observation interval, and the remaining time comparison
uses only the total jump rates of the base path. -/
theorem continuousOn_shortRangeRatePathKernel [DecidableEq ι] (i j : ι) :
    ContinuousOn (fun p : ShortRangeRatePath ι a b × (ℝ × ℝ) =>
      shortRangeRatePathKernel p.1 p.2.1 p.2.2 i j)
      (shortRangeRatePathAdmissible ι a b ×ˢ shortRangeTimeTriangle a b) := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨A, s, t⟩ := p
  have hpA : A ∈ shortRangeRatePathAdmissible ι a b := hp.1
  have hpT : (s,t) ∈ shortRangeTimeTriangle a b := hp.2
  let n : ℝ := Fintype.card ι
  let C := (b-a)*n + 2*n*‖A‖
  have hab : a ≤ b := hpT.1.trans (hpT.2.1.trans hpT.2.2)
  have hC : 0 ≤ C := by dsimp only [C,n]; positivity
  have hC' : 0 < C+1 := by positivity
  refine ⟨ε/(C+1), div_pos hε hC', ?_⟩
  rintro ⟨B, v, w⟩ hq hqδ
  have hqA : B ∈ shortRangeRatePathAdmissible ι a b := hq.1
  have hqT : (v,w) ∈ shortRangeTimeTriangle a b := hq.2
  have hs : s ∈ Icc a b := ⟨hpT.1,hpT.2.1.trans hpT.2.2⟩
  have hv : v ∈ Icc a b := ⟨hqT.1,hqT.2.1.trans hqT.2.2⟩
  have ht : t ∈ Icc s b := hpT.2
  have hw : w ∈ Icc v b := hqT.2
  have hSym (D : ShortRangeRatePath ι a b) (hD : D ∈ shortRangeRatePathAdmissible ι a b)
      (u : ℝ) (hu : u ∈ Icc a b) (k l : ι) : shortRangeRatePathExtend D u k l = shortRangeRatePathExtend D u l k := by
    simp only [shortRangeRatePathExtend_apply _ hu]
    exact (hD ⟨u,hu⟩ k l).1
  have hRate (D : ShortRangeRatePath ι a b) (hD : D ∈ shortRangeRatePathAdmissible ι a b)
      (u : ℝ) (hu : u ∈ Icc a b) (k l : ι) : 0 ≤ shortRangeRatePathExtend D u k l := by
    simp only [shortRangeRatePathExtend_apply _ hu]
    exact (hD ⟨u,hu⟩ k l).2
  have hMass (u : ℝ) (hu : u ∈ Icc a b) (k : ι) : (∑ l, shortRangeRatePathExtend A u k l) ≤ n*‖A‖ := by
    unfold n
    calc
      _ ≤ ∑ _l : ι, ‖A‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [shortRangeRatePathExtend_apply _ hu]
        exact (le_abs_self _).trans ((norm_le_pi_norm (A ⟨u,hu⟩ k) l).trans
          ((norm_le_pi_norm (A ⟨u,hu⟩) k).trans (A.norm_coe_le_norm ⟨u,hu⟩)))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hTime := (shortRangeRatePathKernel_spec A).abs_sub_le_of_rate_mass (continuousOn_shortRangeRatePathExtend A)
    (hSym A hpA) (hRate A hpA) hMass hv hs hw ht i j
  have hPath := (shortRangeRatePathKernel_spec B).abs_entry_sub_le_of_rate_diff (shortRangeRatePathKernel_spec A)
    (continuousOn_shortRangeRatePathExtend B) (continuousOn_shortRangeRatePathExtend A)
    (hSym B hqA) (hSym A hpA) (hRate B hqA) (hRate A hpA) (norm_nonneg (B-A)) hv hw
    (fun u hu k l => shortRangeRatePathExtend_abs_sub_le B A (Icc_subset_Icc hv.1 hw.2 hu) k l) i j
  let d := dist (B,(v,w)) (A,(s,t))
  have hd₁ : ‖B-A‖ ≤ d := by rw [← dist_eq_norm, show d = max (dist B A) (dist (v,w) (s,t)) by rfl]; exact le_max_left _ _
  have hd₂ : |v-s| ≤ d := by simp only [d, Prod.dist_eq, Real.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hd₃ : |w-t| ≤ d := by simp only [d, Prod.dist_eq, Real.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hPath' := hPath.trans (mul_le_mul (sub_le_sub hw.2 hv.1)
    (mul_le_mul_of_nonneg_left hd₁ (by positivity : 0 ≤ n)) (by positivity) (sub_nonneg.mpr hab))
  have hTime' := hTime.trans (mul_le_mul_of_nonneg_left (add_le_add hd₂ hd₃) (by positivity : 0 ≤ n*‖A‖))
  have hBound := (abs_sub_le (shortRangeRatePathKernel B v w i j) (shortRangeRatePathKernel A v w i j)
    (shortRangeRatePathKernel A s t i j)).trans (add_le_add hPath' hTime')
  have hd : d < ε/(C+1) := hqδ
  rw [Real.dist_eq]
  refine hBound.trans_lt ?_
  have hSmall := (lt_div_iff₀ hC').mp hd
  change (b-a)*(n*d) + n*‖A‖*(d+d) < ε
  have hSum : (b-a)*(n*d) + n*‖A‖*(d+d) = d*C := by dsimp only [C]; ring
  rw [hSum]
  linarith only [hSmall, dist_nonneg (x := (B,(v,w))) (y := (A,(s,t)))]

/-- The finite evolution as a jointly measurable entry, extended by zero
outside admissible rates and the ordered time triangle. -/
noncomputable def shortRangeMeasurableKernelEntry [DecidableEq ι] (i j : ι) :
    ShortRangeRatePath ι a b × (ℝ × ℝ) → ℝ := by
  classical
  exact (shortRangeRatePathAdmissible ι a b ×ˢ shortRangeTimeTriangle a b).piecewise
    (fun p => shortRangeRatePathKernel p.1 p.2.1 p.2.2 i j) 0

theorem measurable_shortRangeMeasurableKernelEntry [DecidableEq ι] (i j : ι) :
    Measurable (shortRangeMeasurableKernelEntry (a := a) (b := b) i j) := by
  classical
  exact (continuousOn_shortRangeRatePathKernel i j).measurable_piecewise continuous_zero.continuousOn
    ((isClosed_shortRangeRatePathAdmissible ι a b).prod (isClosed_shortRangeTimeTriangle a b)).measurableSet

theorem shortRangeMeasurableKernelEntry_apply [DecidableEq ι] (i j : ι)
    {A : ShortRangeRatePath ι a b} (hA : A ∈ shortRangeRatePathAdmissible ι a b)
    {s t : ℝ} (ht : (s,t) ∈ shortRangeTimeTriangle a b) :
    shortRangeMeasurableKernelEntry i j (A,(s,t)) = shortRangeRatePathKernel A s t i j := by
  classical
  exact piecewise_eq_of_mem _ _ _ (show (A,(s,t)) ∈ shortRangeRatePathAdmissible ι a b ×ˢ shortRangeTimeTriangle a b
    from ⟨hA,ht⟩)

end LevyProbe
