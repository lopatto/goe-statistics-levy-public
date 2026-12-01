module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Energy and mass identities for the finite short-range equation in LSY v4, §3.5. -/

@[expose] public section

noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace LevyProbe

variable {ι : Type*} [Fintype ι]

/-- `universalityperturbation2`: the forward generator in LSY (3.63).
The rate vanishes on edges excluded by the short-range cutoff. -/
def shortRangeGenerator (rate : ι → ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, rate i j * (f j - f i)

theorem shortRangeGenerator_sub (rate : ι → ι → ℝ) (f g : ι → ℝ) :
    shortRangeGenerator rate (f - g) = shortRangeGenerator rate f - shortRangeGenerator rate g := by
  ext i
  simp only [shortRangeGenerator, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- `universalityperturbation2`: the Green identity with the sum over ordered edges. -/
theorem sum_mul_shortRangeGenerator_eq (rate : ι → ι → ℝ)
    (hSym : ∀ i j, rate i j = rate j i) (f g : ι → ℝ) :
    (∑ i, f i * shortRangeGenerator rate g i) =
      -(1 / 2) * ∑ i, ∑ j, rate i j * (f j - f i) * (g j - g i) := by
  let term (i j : ι) := f i * (rate i j * (g j - g i))
  have hswap : (∑ i, ∑ j, term j i) = ∑ i, ∑ j, term i j := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, term i j := by simp only [shortRangeGenerator, term, Finset.mul_sum]
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j, (term i j + term j i) := by
      simp only [Finset.sum_add_distrib, hswap]
      ring
    _ = _ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold term
      rw [hSym j i]
      ring

/-- `universalityperturbation2`: a symmetric rate generator preserves total mass. -/
theorem sum_shortRangeGenerator_eq_zero (rate : ι → ι → ℝ)
    (hSym : ∀ i j, rate i j = rate j i) (g : ι → ℝ) :
    (∑ i, shortRangeGenerator rate g i) = 0 := by
  simpa using sum_mul_shortRangeGenerator_eq rate hSym (fun _ => 1) g

/-- `universalityperturbation2`: the linear parabolic equation with a time-dependent rate. -/
def ShortRangeSolutionOn (rate : ℝ → ι → ι → ℝ) (f : ℝ → ι → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt f (shortRangeGenerator (rate t) (f t)) s t

theorem ShortRangeSolutionOn.continuousOn {rate : ℝ → ι → ι → ℝ}
    {f : ℝ → ι → ℝ} {s : Set ℝ} (hf : ShortRangeSolutionOn rate f s) : ContinuousOn f s :=
  fun t ht => (hf t ht).continuousWithinAt

theorem ShortRangeSolutionOn.sub {rate : ℝ → ι → ι → ℝ}
    {f g : ℝ → ι → ℝ} {s : Set ℝ}
    (hf : ShortRangeSolutionOn rate f s) (hg : ShortRangeSolutionOn rate g s) :
    ShortRangeSolutionOn rate (fun t => f t - g t) s := by
  intro t ht
  rw [shortRangeGenerator_sub]
  exact (hf t ht).sub (hg t ht)

/-- `universalityperturbation2`: exact time derivative of the squared Euclidean norm. -/
theorem ShortRangeSolutionOn.hasDerivWithinAt_energy {rate : ℝ → ι → ι → ℝ}
    {f : ℝ → ι → ℝ} {s : Set ℝ} (hf : ShortRangeSolutionOn rate f s)
    {t : ℝ} (ht : t ∈ s) (hSym : ∀ i j, rate t i j = rate t j i) :
    HasDerivWithinAt (fun u => ∑ i, (f u i)^2)
      (-(∑ i, ∑ j, rate t i j * (f t j - f t i)^2)) s t := by
  have hCoord := hasDerivWithinAt_pi.mp (hf t ht)
  have hTerm (i : ι) : HasDerivWithinAt (fun u => (f u i)^2)
      (2 * (f t i * shortRangeGenerator (rate t) (f t) i)) s t := by
    convert (hCoord i).pow 2 using 1
    ring
  have hSum : HasDerivWithinAt (fun u => ∑ i, (f u i)^2)
      (∑ i, 2 * (f t i * shortRangeGenerator (rate t) (f t) i)) s t :=
    HasDerivWithinAt.fun_sum (fun i _ => hTerm i)
  convert hSum using 1
  rw [← Finset.mul_sum, sum_mul_shortRangeGenerator_eq (rate t) hSym]
  simp only [pow_two, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private theorem antitoneOn_of_hasDerivWithinAt_nonpos_on_convex {s : Set ℝ}
    (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t) (hle : ∀ t ∈ s, f' t ≤ 0) :
    AntitoneOn f s :=
  antitoneOn_of_hasDerivWithinAt_nonpos hs (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
    (fun t ht => hle t (interior_subset ht))

/-- `universalityperturbation2`: the short-range equation dissipates squared norm. -/
theorem ShortRangeSolutionOn.antitoneOn_energy {rate : ℝ → ι → ι → ℝ}
    {f : ℝ → ι → ℝ} {s : Set ℝ} (hf : ShortRangeSolutionOn rate f s)
    (hs : Convex ℝ s) (hSym : ∀ t ∈ s, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ s, ∀ i j, 0 ≤ rate t i j) :
    AntitoneOn (fun u => ∑ i, (f u i)^2) s := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos_on_convex hs
  · exact fun t ht => hf.hasDerivWithinAt_energy ht (hSym t ht)
  · exact fun t ht => neg_nonpos.mpr
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hRate t ht i j) (sq_nonneg _))

/-- `universalityperturbation2`: two forward short-range solutions with the same initial
value agree throughout the time interval. -/
theorem ShortRangeSolutionOn.eqOn_of_eq_left {rate : ℝ → ι → ι → ℝ}
    {f g : ℝ → ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ShortRangeSolutionOn rate f (Icc a b)) (hg : ShortRangeSolutionOn rate g (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    (hInit : f a = g a) : EqOn f g (Icc a b) := by
  intro t ht
  have h := (hf.sub hg).antitoneOn_energy (convex_Icc a b) hSym hRate
    (left_mem_Icc.mpr hab) ht ht.1
  simp only [Pi.sub_apply, hInit, sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at h
  ext i
  have hi : (f t i - g t i)^2 ≤ ∑ j, (f t j - g t j)^2 :=
    Finset.single_le_sum (f := fun j => (f t j - g t j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [hi.trans h]


/-- `universalityperturbation2`: along a symmetric short-range flow, the total mass has
zero derivative. -/
theorem ShortRangeSolutionOn.hasDerivWithinAt_mass {rate : ℝ → ι → ι → ℝ}
    {f : ℝ → ι → ℝ} {s : Set ℝ} (hf : ShortRangeSolutionOn rate f s)
    {t : ℝ} (ht : t ∈ s) (hSym : ∀ i j, rate t i j = rate t j i) :
    HasDerivWithinAt (fun u => ∑ i, f u i) 0 s t := by
  have h : HasDerivWithinAt (fun u => ∑ i, f u i)
      (∑ i, shortRangeGenerator (rate t) (f t) i) s t :=
    HasDerivWithinAt.fun_sum (fun i _ => hasDerivWithinAt_pi.mp (hf t ht) i)
  rwa [sum_shortRangeGenerator_eq_zero (rate t) hSym] at h

/-- `universalityperturbation2`: the finite short-range flow conserves total mass. -/
theorem ShortRangeSolutionOn.sum_eq_sum_left {rate : ℝ → ι → ι → ℝ}
    {f : ℝ → ι → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ShortRangeSolutionOn rate f (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i) {t : ℝ} (ht : t ∈ Icc a b) :
    (∑ i, f t i) = ∑ i, f a i := by
  let M (u : ℝ) := ∑ i, f u i
  have hM (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt M 0 (Icc a b) u :=
    hf.hasDerivWithinAt_mass hu (hSym u hu)
  have hneg (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun v => -M v) 0 (Icc a b) u := by
    have h := (hM u hu).neg
    rw [neg_zero] at h
    exact h
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos_on_convex (convex_Icc a b)
    hM (fun _ _ => le_rfl) (left_mem_Icc.mpr hab) ht ht.1
  have hantiNeg := antitoneOn_of_hasDerivWithinAt_nonpos_on_convex (convex_Icc a b)
    hneg (fun _ _ => le_rfl) (left_mem_Icc.mpr hab) ht ht.1
  exact le_antisymm hanti (neg_le_neg_iff.mp hantiNeg)

private theorem hasDerivAt_min_zero_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (min y 0)^2) (2 * min x 0) x := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := (0 : ℝ))
    (g := fun z : ℝ => 2 * min z 0) ?_ ?_ ?_ x
  · intro y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · rw [min_eq_left hlt.le]
      have hp : HasDerivAt (fun z : ℝ => z^2) (2 * y) y := by
        convert hasDerivAt_pow 2 y using 1
        ring
      apply hp.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with z hz
      rw [min_eq_left (le_of_lt (mem_Iio.mp hz))]
    · rw [min_eq_right hgt.le, mul_zero]
      apply (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      simp [min_eq_right (le_of_lt (mem_Ioi.mp hz))]
  · exact ((continuous_id.min continuous_const).pow 2).continuousAt
  · exact (continuous_const.mul (continuous_id.min continuous_const)).continuousAt

/-- `universalityperturbation2`: the squared negative part dissipates under the
finite short-range flow, hence the solution operator is positive. -/
theorem ShortRangeSolutionOn.nonneg_at {rate : ℝ → ι → ι → ℝ}
    {f : ℝ → ι → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ShortRangeSolutionOn rate f (Icc a b))
    (hSym : ∀ t ∈ Icc a b, ∀ i j, rate t i j = rate t j i)
    (hRate : ∀ t ∈ Icc a b, ∀ i j, 0 ≤ rate t i j)
    (hInit : ∀ i, 0 ≤ f a i) {t : ℝ} (ht : t ∈ Icc a b) (i : ι) : 0 ≤ f t i := by
  let Φ (u : ℝ) := ∑ j, (min (f u j) 0)^2
  let Ψ (u : ℝ) := ∑ j, 2 * min (f u j) 0 * shortRangeGenerator (rate u) (f u) j
  have hDer (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt Φ (Ψ u) (Icc a b) u := by
    apply HasDerivWithinAt.fun_sum
    intro j _
    have hj : HasDerivWithinAt (fun v : ℝ => f v j)
        (shortRangeGenerator (rate u) (f u) j) (Icc a b) u :=
      hasDerivWithinAt_pi.mp (hf u hu) j
    exact (hasDerivAt_min_zero_sq (f u j)).comp_hasDerivWithinAt u hj
  have hΨ (u : ℝ) (hu : u ∈ Icc a b) : Ψ u ≤ 0 := by
    let v (j : ι) := min (f u j) 0
    have hm : Monotone (fun x : ℝ => min x 0) := fun _ _ h => min_le_min h le_rfl
    have hterm (j k : ι) : 0 ≤ (v k - v j) * (f u k - f u j) := by
      rcases le_total (f u j) (f u k) with h | h
      · exact mul_nonneg (sub_nonneg.mpr (hm h)) (sub_nonneg.mpr h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm h)) (sub_nonpos.mpr h)
    change (∑ j, 2 * v j * shortRangeGenerator (rate u) (f u) j) ≤ 0
    simp only [mul_assoc, ← Finset.mul_sum, sum_mul_shortRangeGenerator_eq (rate u) (hSym u hu)]
    have hsum : 0 ≤ ∑ j, ∑ k, rate u j k * ((v k - v j) * (f u k - f u j)) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (hRate u hu j k) (hterm j k)
    nlinarith only [hsum]
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos_on_convex (convex_Icc a b)
    hDer hΨ (left_mem_Icc.mpr hab) ht ht.1
  have hzero : Φ a = 0 := by simp [Φ, min_eq_right (hInit _), hInit]
  have hsquare : (min (f t i) 0)^2 ≤ Φ t :=
    Finset.single_le_sum (f := fun j => (min (f t j) 0)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hmin : min (f t i) 0 = 0 := by rw [hzero] at hanti; nlinarith only [hsquare.trans hanti]
  exact hmin ▸ (min_le_left (f t i) 0)

end LevyProbe
