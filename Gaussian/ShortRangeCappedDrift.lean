module

public import Gaussian.DysonTimePartitionIntegral
public import Gaussian.ShortRangeDyadicGrid
public import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Adapted time integrals and continuous caps for localization. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval NNReal Topology

namespace LevyProbe

/-- The time integral of a continuous adapted drift is measurable at its right
endpoint. The approximation samples only points in the deterministic integration interval. -/
theorem measurable_shortRange_timeIntegral_of_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {a b : ℝ≥0} (hab : a ≤ b) (D : ℝ → Ω → ℝ)
    (hC : ∀ w, ContinuousOn (fun u => D u w) (Icc (a:ℝ) b))
    (hA : ∀ (u : ℝ≥0), Measurable[ℱ u] (D u)) :
    Measurable[ℱ b] (fun w => ∫ u in (a:ℝ)..b, D u w) := by
  let t (k j : ℕ) := matrixBrownianShiftedDyadicTime a (b-a) k j
  have hMono (k : ℕ) : Monotone (t k) := monotone_matrixBrownianShiftedDyadicTime a _ k
  have hLeft (k : ℕ) : t k 0 = a := by simp [t,matrixBrownianShiftedDyadicTime]
  have hRight (k : ℕ) : t k (2^k) = b := by
    simp only [t,matrixBrownianShiftedDyadicTime,matrixBrownianDyadicTime_last,add_tsub_cancel_of_le hab]
  let L (k : ℕ) (w : Ω) := ∑ j ∈ Finset.range (2^k),
    ((t k (j+1):ℝ)-t k j)*D (t k j) w
  have hL (k : ℕ) : Measurable[ℱ b] (L k) := by
    apply Finset.measurable_fun_sum
    intro j hj
    have ht : t k j ≤ b := (hMono k (Finset.mem_range.mp hj).le).trans_eq (hRight k)
    exact measurable_const.mul ((hA (t k j)).mono (ℱ.mono ht) le_rfl)
  have hLim (w : Ω) : Tendsto (fun k => L k w) atTop (𝓝 (∫ u in (a:ℝ)..b, D u w)) := by
    apply tendsto_leftSum_intervalIntegral_of_continuousOn (by exact_mod_cast hab) (hC w)
      (fun k j => (t k j : ℝ)) (fun k => 2^k)
      (fun k _ _ h => NNReal.coe_le_coe.mpr (hMono k h))
      (fun k => congrArg NNReal.toReal (hLeft k))
      (fun k => congrArg NNReal.toReal (hRight k))
    intro δ hδ
    filter_upwards [(tendsto_matrixBrownianShiftedDyadicTime_mesh (b-a)).eventually_lt_const hδ]
      with k hk j hj
    rwa [matrixBrownianShiftedDyadicTime_mesh a (b-a) hj]
  let _ : MeasurableSpace Ω := ℱ b
  exact measurable_of_tendsto_metrizable hL (tendsto_pi_nhds.mpr hLim)

/-- Continuous clipping to a symmetric interval. -/
def shortRangeCap (C z : ℝ) : ℝ := max (-C) (min C z)

theorem continuous_shortRangeCap (C : ℝ) : Continuous (shortRangeCap C) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem abs_shortRangeCap_le {C : ℝ} (hC : 0 ≤ C) (z : ℝ) :
    |shortRangeCap C z| ≤ C := by
  exact abs_le.mpr ⟨le_max_left ..,max_le (neg_le_self hC) (min_le_left ..)⟩

theorem shortRangeCap_eq_of_abs_le {C z : ℝ} (hz : |z| ≤ C) : shortRangeCap C z = z := by
  rw [shortRangeCap,min_eq_right (abs_le.mp hz).2,max_eq_right (abs_le.mp hz).1]

/-- Cap the instantaneous drift and hold its accumulated value constant after the
horizon. Extending in this way gives a globally bounded finite variation path. -/
def shortRangeCappedPrimitive {Ω : Type*} (b C : ℝ) (v : Ω → ℝ)
    (D : ℝ → Ω → ℝ) (s : ℝ) (w : Ω) : ℝ :=
  v w + ∫ u in (0:ℝ)..min b (max 0 s), shortRangeCap C (D u w)

theorem abs_shortRangeCappedPrimitive_le {Ω : Type*} {b C : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C) (v : Ω → ℝ) (D : ℝ → Ω → ℝ) (s : ℝ) (w : Ω) :
    |shortRangeCappedPrimitive b C v D s w| ≤ |v w|+b*C := by
  have h : 0 ≤ min b (max 0 s) := le_min hb (le_max_left ..)
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := min b (max 0 s)) (f := fun u => shortRangeCap C (D u w))
    (C := C) (fun u _ => by rw [Real.norm_eq_abs]; exact abs_shortRangeCap_le hC _)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg h] at hI
  unfold shortRangeCappedPrimitive
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  exact hI.trans (by simpa only [mul_comm b C] using
    (mul_le_mul_of_nonneg_left (min_le_left b (max 0 s)) hC))

theorem shortRangeCappedPrimitive_eq_of_prefix {Ω : Type*} {b C s : ℝ}
    (hs : s ∈ Icc 0 b) (v : Ω → ℝ) (D : ℝ → Ω → ℝ) (w : Ω)
    (hCap : ∀ u ∈ Icc 0 s, |D u w| ≤ C) :
    shortRangeCappedPrimitive b C v D s w = v w + ∫ u in (0:ℝ)..s, D u w := by
  rw [shortRangeCappedPrimitive,max_eq_right hs.1,min_eq_right hs.2]
  congr 1
  rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.1]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu =>
    shortRangeCap_eq_of_abs_le (hCap u ⟨hu.1.le,hu.2⟩)

theorem continuous_shortRangeCappedPrimitive {Ω : Type*} (b C : ℝ) (v : Ω → ℝ)
    (D : ℝ → Ω → ℝ) (w : Ω) (hD : Continuous (fun u => D u w)) :
    Continuous (fun s => shortRangeCappedPrimitive b C v D s w) := by
  have hCap := (continuous_shortRangeCap C).comp hD
  have hPrim := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => hCap.intervalIntegrable a b) 0
  exact continuous_const.add
    (hPrim.comp (continuous_const.min (continuous_const.max continuous_id)))

theorem measurable_shortRangeCappedPrimitive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (b s : ℝ≥0) (C : ℝ) (v : Ω → ℝ)
    (D : ℝ → Ω → ℝ) (hv : Measurable[ℱ 0] v)
    (hC : ∀ w, Continuous (fun u => D u w))
    (hA : ∀ (u : ℝ≥0), Measurable[ℱ u] (D u)) :
    Measurable[ℱ s] (shortRangeCappedPrimitive b C v D s) := by
  have h0s : (0:ℝ≥0) ≤ s := zero_le
  have hMs : (min b s : ℝ≥0) ≤ s := min_le_right ..
  have hI := measurable_shortRange_timeIntegral_of_adapted ℱ
    (a := 0) (b := min b s) zero_le (fun u w => shortRangeCap C (D u w))
    (fun w => ((continuous_shortRangeCap C).comp (hC w)).continuousOn)
    (fun u => (continuous_shortRangeCap C).measurable.comp (hA u))
  have h := (hv.mono (ℱ.mono h0s) le_rfl).add (hI.mono (ℱ.mono hMs) le_rfl)
  change Measurable[ℱ s] (fun w => v w + ∫ u in (0:ℝ)..min (b:ℝ) (max 0 (s:ℝ)),
    shortRangeCap C (D u w))
  rw [max_eq_right s.coe_nonneg]
  convert h using 1
  funext w
  simp only [NNReal.coe_min,NNReal.coe_zero,Pi.add_apply]

theorem shortRangeCappedPrimitive_sub {Ω : Type*} {a b s : ℝ}
    (ha : 0 ≤ a) (has : a ≤ s) (hs : s ≤ b) (C : ℝ) (v : Ω → ℝ)
    (D : ℝ → Ω → ℝ) (w : Ω) (hD : Continuous (fun u => D u w)) :
    shortRangeCappedPrimitive b C v D s w - shortRangeCappedPrimitive b C v D a w =
      ∫ u in a..s, shortRangeCap C (D u w) := by
  have hCap := (continuous_shortRangeCap C).comp hD
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hCap.intervalIntegrable 0 a) (hCap.intervalIntegrable a s)
  simp only [shortRangeCappedPrimitive,max_eq_right ha,max_eq_right (ha.trans has),
    min_eq_right hs,min_eq_right (has.trans hs)]
  dsimp only [Function.comp_apply] at hAdd
  linarith only [hAdd]

end LevyProbe
