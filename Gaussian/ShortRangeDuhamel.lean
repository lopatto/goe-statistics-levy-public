module

public import Gaussian.ShortRangeKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The backward equation and variation of constants for finite short-range flows. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

private theorem shortRangeGenerator_pairing (rate : ι → ι → ℝ)
    (hSym : ∀ i j, rate i j = rate j i) (f g : ι → ℝ) :
    (∑ i, f i * shortRangeGenerator rate g i) =
      ∑ i, shortRangeGenerator rate f i * g i := by
  simp_rw [mul_comm (shortRangeGenerator rate f _) (g _)]
  rw [sum_mul_shortRangeGenerator_eq rate hSym, sum_mul_shortRangeGenerator_eq rate hSym]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem hasDerivWithinAt_shortRange_pairing
    {rate : ι → ι → ℝ} (hSym : ∀ i j, rate i j = rate j i)
    {f g : ℝ → ι → ℝ} {force : ι → ℝ} {s : Set ℝ} {u : ℝ}
    (hf : ∀ i, HasDerivWithinAt (fun v => f v i)
      (-shortRangeGenerator rate (f u) i) s u)
    (hg : ∀ i, HasDerivWithinAt (fun v => g v i)
      (shortRangeGenerator rate (g u) i + force i) s u) :
    HasDerivWithinAt (fun v => ∑ i, f v i * g v i) (∑ i, f u i * force i) s u := by
  have hCancel :
      (∑ i, (-shortRangeGenerator rate (f u) i * g u i +
        f u i * (shortRangeGenerator rate (g u) i + force i))) =
      ∑ i, f u i * force i := by
    simp only [neg_mul, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [shortRangeGenerator_pairing rate hSym]
    abel
  rw [← hCancel]
  exact HasDerivWithinAt.fun_sum fun i _ => (hf i).mul (hg i)

variable [DecidableEq ι]
variable {rate : ℝ → ι → ι → ℝ} {a b : ℝ} {U : ℝ → ℝ → Matrix ι ι ℝ}

/-- `universalityperturbation2`: the derivative of a kernel entry in its starting
time follows the negative generator acting on the row of the kernel. -/
theorem ShortRangeKernelOn.hasDerivWithinAt_start (hU : ShortRangeKernelOn rate a b U)
    (hCont : ∀ i j, ContinuousOn (fun u => rate u i j) (Icc a b))
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    {t : ℝ} (ht : t ∈ Icc a b) (i j : ι) {u : ℝ} (hu : u ∈ Icc a t) :
    HasDerivWithinAt (fun v => U v t i j)
      (-shortRangeGenerator (rate u) (fun k => U u t i k) j) (Icc a t) u := by
  let reverse (v : ℝ) := t - v
  have hMaps₁ : MapsTo reverse (Icc 0 (t - a)) (Icc a b) := by
    intro v hv
    exact ⟨by dsimp [reverse]; linarith [hv.2],
      by dsimp [reverse]; linarith [hv.1, ht.2]⟩
  have hMaps₂ : MapsTo reverse (Icc a t) (Icc 0 (t - a)) := by
    intro v hv
    exact ⟨by dsimp [reverse]; linarith [hv.2],
      by dsimp [reverse]; linarith [hv.1]⟩
  have hReverse : Continuous reverse := continuous_const.sub continuous_id
  obtain ⟨V, hV⟩ := exists_shortRangeKernelOn
    (fun i j => (hCont i j).comp hReverse.continuousOn hMaps₁)
  have hStart : (0 : ℝ) ∈ Icc 0 (t - a) := ⟨le_rfl, sub_nonneg.mpr ht.1⟩
  let row (v : ℝ) (k : ι) := V 0 (reverse v) k i
  have hRow (v : ℝ) (hv : v ∈ Icc a t) (k : ι) :
      HasDerivWithinAt (fun r => row r k) (-shortRangeGenerator (rate v) (row v) k)
        (Icc a t) v := by
    have h := hasDerivWithinAt_pi.mp
      (hV.solution 0 hStart i (reverse v) (hMaps₂ hv)) k
    have hInner : HasDerivWithinAt reverse (-1) (Icc a t) v := by
      simpa [reverse] using
        ((hasDerivAt_const v t).fun_sub (hasDerivAt_id v)).hasDerivWithinAt (s := Icc a t)
    simpa [Function.comp_def, row, reverse] using h.comp v hInner hMaps₂
  have hTerminal : row t = fun k => (1 : Matrix ι ι ℝ) k i := by
    funext k
    simp only [row, reverse, sub_self, hV.initial 0 hStart]
  have hEq (v : ℝ) (hv : v ∈ Icc a t) (k : ι) : U v t i k = row v k := by
    have hv' : v ∈ Icc a b := Icc_subset_Icc_right ht.2 hv
    let col (r : ℝ) (l : ι) := U v r l k
    let pair (r : ℝ) := ∑ l, row r l * col r l
    have hPair (r : ℝ) (hr : r ∈ Icc v t) :
        HasDerivWithinAt pair 0 (Icc v t) r := by
      have hr' : r ∈ Icc a t := Icc_subset_Icc_left hv.1 hr
      simpa only [pair, mul_zero, Finset.sum_const_zero] using
        (hasDerivWithinAt_shortRange_pairing (hSym r (Icc_subset_Icc_right ht.2 hr'))
          (force := fun _ => 0)
          (fun l => (hRow r hr' l).mono (Icc_subset_Icc_left hv.1))
          (fun l => by
            simpa only [add_zero] using
              (hasDerivWithinAt_pi.mp
                (hU.solution v hv' k r (Icc_subset_Icc_right ht.2 hr)) l).mono
                (Icc_subset_Icc_right ht.2)))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.2
      (fun r hr => (hPair r hr).continuousWithinAt)
      (fun r hr => (hPair r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
      (ContinuousOn.intervalIntegrable_of_Icc hv.2
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc v t)))
    have hValue : pair t = pair v := by
      apply sub_eq_zero.mp
      simpa only [intervalIntegral.integral_zero] using hFTC.symm
    simpa [pair, col, hTerminal, hU.initial v hv', Matrix.one_apply, apply_ite] using hValue
  have hValue : (fun k => U u t i k) = row u := funext (hEq u hu)
  rw [hValue]
  exact (hRow u hu j).congr_of_mem (fun v hv => hEq v hv j) hu

/-- `universalityperturbation2`: a forced finite short-range solution satisfies
the variation-of-constants formula (LSY v4, equation (3.52)). -/
theorem ShortRangeKernelOn.duhamel (hU : ShortRangeKernelOn rate a b U)
    (hCont : ∀ i j, ContinuousOn (fun u => rate u i j) (Icc a b))
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    {g force : ℝ → ι → ℝ}
    (hg : ∀ u ∈ Icc s t, HasDerivWithinAt g
      (shortRangeGenerator (rate u) (g u) + force u) (Icc s t) u)
    (hForce : ContinuousOn force (Icc s t)) (i : ι) :
    g t i = (U s t).mulVec (g s) i +
      ∫ u in s..t, (U u t).mulVec (force u) i := by
  have ht' : t ∈ Icc a b := Icc_subset_Icc_left hs.1 ht
  let pair (u : ℝ) := ∑ j, U u t i j * g u j
  have hBack (u : ℝ) (hu : u ∈ Icc s t) (j : ι) :
      HasDerivWithinAt (fun v => U v t i j)
        (-shortRangeGenerator (rate u) (fun k => U u t i k) j) (Icc s t) u :=
    (hU.hasDerivWithinAt_start hCont hSym ht' i j (Icc_subset_Icc_left hs.1 hu)).mono
      (Icc_subset_Icc_left hs.1)
  have hPair (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivWithinAt pair ((U u t).mulVec (force u) i) (Icc s t) u := by
    exact hasDerivWithinAt_shortRange_pairing
      (hSym u (Icc_subset_Icc hs.1 ht.2 hu)) (hBack u hu)
      (hasDerivWithinAt_pi.mp (hg u hu))
  have hIntegral : IntervalIntegrable (fun u => (U u t).mulVec (force u) i) volume s t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.1
    unfold Matrix.mulVec dotProduct
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hEntry : ContinuousOn (fun u => U u t i j) (Icc s t) :=
      fun u hu => (hBack u hu j).continuousWithinAt
    exact hEntry.mul ((continuous_apply j).comp_continuousOn hForce)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun u hu => (hPair u hu).continuousWithinAt)
    (fun u hu => (hPair u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    hIntegral
  have hEnd : pair t = g t i := by
    change (U t t).mulVec (g t) i = _
    rw [hU.initial t ht', Matrix.one_mulVec]
  rw [hEnd] at hFTC
  change g t i = pair s + _
  linarith

/-- `universalityperturbation2`: a stochastic row of the finite kernel
contracts the supremum bound of the initial vector. -/
theorem ShortRangeKernelOn.abs_mulVec_le (hU : ShortRangeKernelOn rate a b U)
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) {v : ι → ℝ} {C : ℝ}
    (hv : ∀ j, |v j| ≤ C) (i : ι) :
    |(U s t).mulVec v i| ≤ C := by
  unfold Matrix.mulVec dotProduct
  calc
    _ ≤ ∑ j, |U s t i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, U s t i j * |v j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (hU.nonneg hSym hRate hs ht i j)]
    _ ≤ ∑ j, U s t i j * C :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hU.nonneg hSym hRate hs ht i j)
    _ = C := by rw [← Finset.sum_mul, hU.sum_row hSym hRate hs ht, one_mul]

/-- `universalityperturbation2`: the zero-initial-data forced estimate
used in LSY v4, equation (3.52). -/
theorem ShortRangeKernelOn.abs_le_time_mul_force (hU : ShortRangeKernelOn rate a b U)
    (hCont : ∀ i j, ContinuousOn (fun u => rate u i j) (Icc a b))
    (hSym : ∀ u ∈ Icc a b, ∀ i j, rate u i j = rate u j i)
    (hRate : ∀ u ∈ Icc a b, ∀ i j, 0 ≤ rate u i j)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    {g force : ℝ → ι → ℝ}
    (hg : ∀ u ∈ Icc s t, HasDerivWithinAt g
      (shortRangeGenerator (rate u) (g u) + force u) (Icc s t) u)
    (hForce : ContinuousOn force (Icc s t)) (hInit : g s = 0)
    {C : ℝ} (hBound : ∀ u ∈ Icc s t, ∀ j, |force u j| ≤ C) (i : ι) :
    |g t i| ≤ (t - s) * C := by
  rw [hU.duhamel hCont hSym hs ht hg hForce i, hInit, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
  have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => (U u t).mulVec (force u) i) (a := s) (b := t) (C := C) fun u hu => by
      have hu' : u ∈ Icc s t := Ioc_subset_Icc_self (by rwa [uIoc_of_le ht.1] at hu)
      rw [Real.norm_eq_abs]
      exact hU.abs_mulVec_le hSym hRate ⟨hs.1.trans hu'.1, hu'.2.trans ht.2⟩
        ⟨hu'.2, ht.2⟩
        (fun j => hBound u hu' j) i
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm C] using hIntegral

/-- `universalityperturbation2`: compare the full kernel with the kernel of a
truncation by inserting the omitted generator between them (LSY v4, (4.58)). -/
theorem ShortRangeKernelOn.duhamel_truncation
    {cut tail : ℝ → ι → ι → ℝ} {V : ℝ → ℝ → Matrix ι ι ℝ}
    (hU : ShortRangeKernelOn cut a b U)
    (hV : ShortRangeKernelOn (fun u i j => cut u i j + tail u i j) a b V)
    (hCut : ∀ i j, ContinuousOn (fun u => cut u i j) (Icc a b))
    (hTail : ∀ i j, ContinuousOn (fun u => tail u i j) (Icc a b))
    (hSym : ∀ u ∈ Icc a b, ∀ i j, cut u i j + tail u i j = cut u j i + tail u j i)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) (i j : ι) :
    V s t i j = U s t i j +
      ∫ u in s..t, (V u t).mulVec (shortRangeGenerator (tail u) (fun k => U s u k j)) i := by
  have ht' : t ∈ Icc a b := Icc_subset_Icc_left hs.1 ht
  let col (u : ℝ) (k : ι) := U s u k j
  let err (u : ℝ) := (V u t).mulVec (shortRangeGenerator (tail u) (col u)) i
  let pair (u : ℝ) := (V u t).mulVec (col u) i
  have hBack (u : ℝ) (hu : u ∈ Icc s t) (k : ι) :=
    (hV.hasDerivWithinAt_start (fun l m => (hCut l m).add (hTail l m)) hSym ht' i k
      (Icc_subset_Icc_left hs.1 hu)).mono (Icc_subset_Icc_left hs.1)
  have hPair (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivWithinAt pair (-err u) (Icc s t) u := by
    have hCol (k : ι) : HasDerivWithinAt (fun v => col v k)
        (shortRangeGenerator (fun l m => cut u l m + tail u l m) (col u) k +
          -shortRangeGenerator (tail u) (col u) k) (Icc s t) u := by
      have h := (hasDerivWithinAt_pi.mp
        (hU.solution s hs j u (Icc_subset_Icc_right ht.2 hu)) k).mono (Icc_subset_Icc_right ht.2)
      simpa [shortRangeGenerator, add_mul, Finset.sum_add_distrib, col] using h
    simpa only [pair, err, Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib] using
      (hasDerivWithinAt_shortRange_pairing (hSym u (Icc_subset_Icc hs.1 ht.2 hu))
        (hBack u hu) hCol)
  have hContinuous : ContinuousOn err (Icc s t) := by
    unfold err Matrix.mulVec dotProduct
    refine continuousOn_finsetSum _ fun k _ => ?_
    have hEntry : ContinuousOn (fun u => V u t i k) (Icc s t) :=
      fun u hu => (hBack u hu k).continuousWithinAt
    have hCol (l : ι) : ContinuousOn (fun u => col u l) (Icc s t) :=
      ((continuous_apply l).comp_continuousOn (hU.solution s hs j).continuousOn).mono
        (Icc_subset_Icc_right ht.2)
    refine hEntry.mul ?_
    unfold shortRangeGenerator
    exact continuousOn_finsetSum _ fun l _ =>
      ((hTail k l).mono (Icc_subset_Icc hs.1 ht.2)).mul ((hCol l).sub (hCol k))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun u hu => (hPair u hu).continuousWithinAt)
    (fun u hu => (hPair u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    (ContinuousOn.intervalIntegrable_of_Icc ht.1 hContinuous.neg)
  have hStart : pair s = V s t i j := by
    simp [pair, col, Matrix.mulVec, dotProduct, hU.initial s hs, Matrix.one_apply, apply_ite]
  have hEnd : pair t = U s t i j := by
    simp [pair, col, hV.initial t ht']
  rw [intervalIntegral.integral_neg, hStart, hEnd] at hFTC
  change V s t i j = U s t i j + ∫ u in s..t, err u
  linarith

end LevyProbe
