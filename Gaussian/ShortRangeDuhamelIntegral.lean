module

public import Gaussian.ShortRangeKernelContinuity
public import Gaussian.ShortRangeGeneratorMatrix
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The continuous integral operator for iterating the short-range Duhamel expansion. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators Matrix

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- The time pairs on which a finite transition kernel is evaluated. -/
def shortRangeTimeTriangle (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}

/-- `universalityperturbation2`: insert the omitted generator between a
left integrand and the more sharply cutoff right transition. -/
def shortRangeDuhamelIntegral (R : ℝ → Matrix ι ι ℝ) (U F : ℝ → ℝ → Matrix ι ι ℝ)
    (s t : ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ u in s..t, (F u t * R u * U s u) i j

/-- At a fixed time pair, the insertion is continuous in its internal time. -/
theorem continuousOn_shortRangeDuhamelIntegrand {a b s t : ℝ}
    {R : ℝ → Matrix ι ι ℝ} {U F : ℝ → ℝ → Matrix ι ι ℝ}
    (hst : (s, t) ∈ shortRangeTimeTriangle a b)
    (hR : ∀ i j, ContinuousOn (fun u => R u i j) (Icc a b))
    (hU : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hF : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (i j : ι) : ContinuousOn (fun u => (F u t * R u * U s u) i j) (Icc s t) := by
  have hFI (k l : ι) : ContinuousOn (fun u => F u t k l) (Icc s t) :=
    (hF k l).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hu => ⟨hst.1.trans hu.1, hu.2, hst.2.2⟩)
  have hUI (k l : ι) : ContinuousOn (fun u => U s u k l) (Icc s t) :=
    (hU k l).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hu => ⟨hst.1, hu.1, hu.2.trans hst.2.2⟩)
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun k _ =>
    (continuousOn_finsetSum _ fun l _ =>
      (hFI i l).mul ((hR l k).mono (Icc_subset_Icc hst.1 hst.2.2))).mul (hUI k j)

/-- `universalityperturbation2`: the Duhamel operation preserves joint
continuity on the time triangle. This justifies iterating the integral
without assuming regularity at unordered time pairs. -/
theorem continuousOn_shortRangeDuhamelIntegral {a b : ℝ}
    {R : ℝ → Matrix ι ι ℝ} {U F : ℝ → ℝ → Matrix ι ι ℝ}
    (hR : ∀ i j, ContinuousOn (fun u => R u i j) (Icc a b))
    (hU : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (hF : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2 i j) (shortRangeTimeTriangle a b))
    (i j : ι) : ContinuousOn (fun p : ℝ × ℝ => shortRangeDuhamelIntegral R U F p.1 p.2 i j)
      (shortRangeTimeTriangle a b) := by
  let T := shortRangeTimeTriangle a b
  let clamp (r : ℝ) := max 0 (min 1 r)
  let time (p : T × ℝ) := (p.1 : ℝ × ℝ).1 +
    ((p.1 : ℝ × ℝ).2 - (p.1 : ℝ × ℝ).1) * clamp p.2
  let f (p : T) (r : ℝ) : ℝ :=
    (F (time (p, r)) (p : ℝ × ℝ).2 * R (time (p, r)) * U (p : ℝ × ℝ).1 (time (p, r))) i j
  have hClamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hpCont : Continuous (fun p : T × ℝ => (p.1 : ℝ × ℝ)) := continuous_subtype_val.comp continuous_fst
  have hsCont : Continuous (fun p : T × ℝ => (p.1 : ℝ × ℝ).1) := continuous_fst.comp hpCont
  have htCont : Continuous (fun p : T × ℝ => (p.1 : ℝ × ℝ).2) := continuous_snd.comp hpCont
  have hTimeCont : Continuous time := hsCont.add ((htCont.sub hsCont).mul (hClamp.comp continuous_snd))
  have hTime (p : T × ℝ) : time p ∈ Icc (p.1 : ℝ × ℝ).1 (p.1 : ℝ × ℝ).2 := by
    have hst := p.1.property.2.1
    have hLo : 0 ≤ clamp p.2 := le_max_left _ _
    have hHi : clamp p.2 ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have hProd := mul_nonneg (sub_nonneg.mpr hst) hLo
    have hOrd := mul_le_mul_of_nonneg_left hHi (sub_nonneg.mpr hst)
    constructor <;> dsimp only [time] <;> linarith only [hProd, hOrd]
  have hFT (k l : ι) : Continuous (fun p : T × ℝ => F (time p) (p.1 : ℝ × ℝ).2 k l) :=
    (hF k l).comp_continuous (hTimeCont.prodMk htCont) fun p =>
      ⟨p.1.property.1.trans (hTime p).1, (hTime p).2, p.1.property.2.2⟩
  have hUT (k l : ι) : Continuous (fun p : T × ℝ => U (p.1 : ℝ × ℝ).1 (time p) k l) :=
    (hU k l).comp_continuous (hsCont.prodMk hTimeCont) fun p =>
      ⟨p.1.property.1, (hTime p).1, (hTime p).2.trans p.1.property.2.2⟩
  have hRT (k l : ι) : Continuous (fun p : T × ℝ => R (time p) k l) :=
    (hR k l).comp_continuous hTimeCont fun p =>
      ⟨p.1.property.1.trans (hTime p).1, (hTime p).2.trans p.1.property.2.2⟩
  have hf : Continuous (Function.uncurry f) := by
    simp only [f, Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ =>
      (continuous_finsetSum _ fun l _ => (hFT i l).mul (hRT l k)).mul (hUT k j)
  have hNorm : Continuous (fun p : T => ∫ r in (0 : ℝ)..1, f p r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1
  have hScale : Continuous (fun p : T => (p : ℝ × ℝ).2 - (p : ℝ × ℝ).1) :=
    (continuous_snd.comp continuous_subtype_val).sub (continuous_fst.comp continuous_subtype_val)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun p : T => shortRangeDuhamelIntegral R U F (p : ℝ × ℝ).1 (p : ℝ × ℝ).2 i j)
  suffices hEq : (fun p : T => shortRangeDuhamelIntegral R U F (p : ℝ × ℝ).1 (p : ℝ × ℝ).2 i j) =
      (fun p : T => ((p : ℝ × ℝ).2 - (p : ℝ × ℝ).1) * ∫ r in (0 : ℝ)..1, f p r) by
    rw [hEq]
    exact hScale.mul hNorm
  funext p
  let s := (p : ℝ × ℝ).1
  let t := (p : ℝ × ℝ).2
  let g (u : ℝ) := (F u t * R u * U s u) i j
  have hEq : (∫ r in (0 : ℝ)..1, f p r) = ∫ r in (0 : ℝ)..1, g (s + (t - s) * r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
    dsimp only [f, time, g, s, t, clamp]
    rw [min_eq_right hr.2, max_eq_right hr.1]
  change (∫ u in s..t, g u) = (t - s) * ∫ r in (0 : ℝ)..1, f p r
  rw [hEq, ← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero, mul_one]
  congr 1
  ring

end LevyProbe
