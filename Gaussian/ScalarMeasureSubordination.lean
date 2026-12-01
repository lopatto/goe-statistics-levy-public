module

public import Gaussian.SpectralMeasureComparison
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Scalar free convolution for arbitrary probability measures at positive height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace LevyProbe

private def scalarSpectralArgument (z : ℂ) (t : ℝ) (m : ℂ) : ℂ :=
  z+(t : ℂ)*m

private theorem scalarSpectralArgument_im (z : ℂ) (t : ℝ) (m : ℂ) :
    (scalarSpectralArgument z t m).im = z.im+t*m.im := by
  simp only [scalarSpectralArgument,Complex.add_im,Complex.im_ofReal_mul]

private theorem scalarSpectralArgument_im_ge (z : ℂ) {t : ℝ} (ht : 0 ≤ t)
    {m : ℂ} (hm : 0 ≤ m.im) : z.im ≤ (scalarSpectralArgument z t m).im := by
  rw [scalarSpectralArgument_im]
  exact le_add_of_nonneg_right (mul_nonneg ht hm)

private theorem norm_scalarSpectralArgument_sub (z : ℂ) {t : ℝ} (ht : 0 ≤ t) (m u : ℂ) :
    ‖scalarSpectralArgument z t m-scalarSpectralArgument z t u‖ = t*‖m-u‖ := by
  have he : scalarSpectralArgument z t m-scalarSpectralArgument z t u =
      (t : ℂ)*(m-u) := by unfold scalarSpectralArgument; ring
  rw [he,norm_mul,Complex.norm_of_nonneg ht]

private def spectralMeasureFixedMap (μ : Measure ℝ) (z : ℂ) (t : ℝ) (m : ℂ) : ℂ :=
  spectralMeasureStieltjes μ (scalarSpectralArgument z t m)

private theorem spectralMeasureFixedMap_im_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : 0 ≤ t) {m : ℂ} (hm : 0 ≤ m.im) :
    0 < (spectralMeasureFixedMap μ z t m).im :=
  spectralMeasureStieltjes_im_pos μ (hz.trans_le (scalarSpectralArgument_im_ge z ht hm))

private theorem norm_spectralMeasureFixedMap_le_inv_height (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : 0 ≤ t) {m : ℂ} (hm : 0 ≤ m.im) :
    ‖spectralMeasureFixedMap μ z t m‖ ≤ z.im⁻¹ := by
  have hp := scalarSpectralArgument_im_ge z ht hm
  exact (norm_spectralMeasureStieltjes_le_inv_height μ (hz.trans_le hp)).trans (inv_anti₀ hz hp)

private def normalizedScalarDifference (m u : ℂ) : ℝ :=
  ‖m-u‖/(Real.sqrt m.im*Real.sqrt u.im)

private theorem ratio_im_scalarSpectralArgument_le {z : ℂ} (hz : 0 < z.im)
    {t : ℝ} (ht : 0 ≤ t) {m : ℂ} (hm : 0 ≤ m.im) (hM : m.im ≤ z.im⁻¹) :
    m.im/(scalarSpectralArgument z t m).im ≤ (z.im^2+t)⁻¹ := by
  rw [← one_div]
  apply (div_le_div_iff₀ (hz.trans_le (scalarSpectralArgument_im_ge z ht hm))
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hz) ht)).2
  have h := mul_le_mul_of_nonneg_left hM (sq_nonneg z.im)
  have he : z.im^2*z.im⁻¹ = z.im := by field_simp [hz.ne']
  rw [he] at h
  rw [scalarSpectralArgument_im,one_mul]
  nlinarith only [h]

private theorem normalizedScalarDifference_fixedMap_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {z : ℂ} (hz : 0 < z.im)
    {t : ℝ} (ht : 0 ≤ t) {m u : ℂ} (hm : 0 < m.im) (hu : 0 < u.im)
    (hmBound : m.im ≤ z.im⁻¹) (huBound : u.im ≤ z.im⁻¹) :
    normalizedScalarDifference (spectralMeasureFixedMap μ z t m)
        (spectralMeasureFixedMap μ z t u) ≤
      (t/(z.im^2+t))*normalizedScalarDifference m u := by
  let a := scalarSpectralArgument z t m
  let b := scalarSpectralArgument z t u
  let M := spectralMeasureFixedMap μ z t m
  let U := spectralMeasureFixedMap μ z t u
  have ha : 0 < a.im := hz.trans_le (scalarSpectralArgument_im_ge z ht hm.le)
  have hb : 0 < b.im := hz.trans_le (scalarSpectralArgument_im_ge z ht hu.le)
  have hM : 0 < M.im := spectralMeasureFixedMap_im_pos μ hz ht hm.le
  have hU : 0 < U.im := spectralMeasureFixedMap_im_pos μ hz ht hu.le
  let c := (z.im^2+t)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (add_nonneg (sq_nonneg _) ht)
  have hBound := norm_spectralMeasureStieltjes_sub_le_im_weights μ ha hb
  change ‖M-U‖ ≤ ‖a-b‖*Real.sqrt (M.im/a.im)*Real.sqrt (U.im/b.im) at hBound
  have hD : ‖a-b‖ = t*‖m-u‖ := norm_scalarSpectralArgument_sub z ht m u
  rw [hD,Real.sqrt_div hM.le,Real.sqrt_div hU.le] at hBound
  have hFactor : Real.sqrt m.im/Real.sqrt a.im*(Real.sqrt u.im/Real.sqrt b.im) ≤ c := by
    have ha' := Real.sqrt_le_sqrt (ratio_im_scalarSpectralArgument_le hz ht hm.le hmBound)
    have hb' := Real.sqrt_le_sqrt (ratio_im_scalarSpectralArgument_le hz ht hu.le huBound)
    rw [Real.sqrt_div hm.le] at ha'
    rw [Real.sqrt_div hu.le] at hb'
    refine (mul_le_mul ha' hb' (by positivity) (Real.sqrt_nonneg c)).trans_eq ?_
    rw [← pow_two,Real.sq_sqrt hc]
  have hNorm : 0 ≤ normalizedScalarDifference m u :=
    div_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc
    normalizedScalarDifference M U ≤ (t*‖m-u‖)/(Real.sqrt a.im*Real.sqrt b.im) := by
      unfold normalizedScalarDifference
      refine (div_le_div_of_nonneg_right hBound (by positivity)).trans_eq ?_
      field_simp [(Real.sqrt_pos.2 ha).ne',(Real.sqrt_pos.2 hb).ne',
        (Real.sqrt_pos.2 hM).ne',(Real.sqrt_pos.2 hU).ne']
      <;> ring
    _ = t*(Real.sqrt m.im/Real.sqrt a.im*(Real.sqrt u.im/Real.sqrt b.im))*
        normalizedScalarDifference m u := by
      unfold normalizedScalarDifference
      field_simp [(Real.sqrt_pos.2 ha).ne',(Real.sqrt_pos.2 hb).ne',
        (Real.sqrt_pos.2 hm).ne',(Real.sqrt_pos.2 hu).ne']
      <;> ring
    _ ≤ (t/(z.im^2+t))*normalizedScalarDifference m u := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFactor ht) hNorm

/-- The scalar free-convolution fixed point for a probability measure
exists and is unique at every positive spectral height. -/
theorem spectralMeasure_freeStieltjes_existsUnique (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    ∃! m : ℂ, 0 < m.im ∧ spectralMeasureStieltjes μ (z+(t : ℂ)*m)=m := by
  let T := spectralMeasureFixedMap μ z t
  let κ := t/(z.im^2+t)
  have hκ₀ : 0 ≤ κ := div_nonneg ht (add_nonneg (sq_nonneg _) ht)
  have hκ : κ < 1 := (div_lt_one (add_pos_of_pos_of_nonneg (sq_pos_of_pos hz) ht)).2
    (lt_add_of_pos_left _ (sq_pos_of_pos hz))
  have hZ (m : ℂ) (hm : 0 ≤ m.im) : 0 < (scalarSpectralArgument z t m).im :=
    hz.trans_le (scalarSpectralArgument_im_ge z ht hm)
  have hT (m : ℂ) (hm : 0 ≤ m.im) : 0 < (T m).im :=
    spectralMeasureFixedMap_im_pos μ hz ht hm
  have hBound (m : ℂ) (hm : 0 ≤ m.im) : (T m).im ≤ z.im⁻¹ :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
      (norm_spectralMeasureFixedMap_le_inv_height μ hz ht hm))
  let m := fun k : ℕ => T^[k] (spectralMeasureStieltjes μ z)
  have hNext (k : ℕ) : T (m k) = m (k+1) := by
    simp only [m,Function.iterate_succ_apply']
  have hIm (k : ℕ) : 0 < (m k).im := by
    induction k with
    | zero => exact spectralMeasureStieltjes_im_pos μ hz
    | succ k ih =>
      rw [← hNext k]
      exact hT _ ih.le
  have hImp (k : ℕ) : (m k).im ≤ z.im⁻¹ := by
    cases k with
    | zero =>
      exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
        (norm_spectralMeasureStieltjes_le_inv_height μ hz))
    | succ k =>
      rw [← hNext k]
      exact hBound _ (hIm k).le
  let d := fun k : ℕ => normalizedScalarDifference (m (k+1)) (m k)
  have hd (k : ℕ) : 0 ≤ d k :=
    div_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hRec (k : ℕ) : d (k+1) ≤ κ*d k := by
    have h := normalizedScalarDifference_fixedMap_le μ hz ht (hIm (k+1)) (hIm k)
      (hImp (k+1)) (hImp k)
    change normalizedScalarDifference (T (m (k+1))) (T (m k)) ≤ κ*d k at h
    simpa only [hNext] using h
  have hGeo (k : ℕ) : d k ≤ κ^k*d 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ κ*d k := hRec k
        _ ≤ κ*(κ^k*d 0) := mul_le_mul_of_nonneg_left ih hκ₀
        _ = _ := by rw [pow_succ]; ring
  have hCau : CauchySeq m := by
    apply cauchySeq_of_le_geometric κ (d 0*z.im⁻¹) hκ
    intro k
    have hS : Real.sqrt (m (k+1)).im*Real.sqrt (m k).im ≤ z.im⁻¹ := by
      have h := mul_le_mul (Real.sqrt_le_sqrt (hImp (k+1))) (Real.sqrt_le_sqrt (hImp k))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact h.trans_eq (by rw [← pow_two,Real.sq_sqrt (inv_nonneg.mpr hz.le)])
    have hEq : ‖m (k+1)-m k‖ = d k*(Real.sqrt (m (k+1)).im*Real.sqrt (m k).im) := by
      unfold d normalizedScalarDifference
      field_simp [(Real.sqrt_pos.2 (hIm (k+1))).ne',(Real.sqrt_pos.2 (hIm k)).ne']
    rw [dist_eq_norm,norm_sub_rev,hEq]
    exact (mul_le_mul_of_nonneg_left hS (hd k)).trans
      ((mul_le_mul_of_nonneg_right (hGeo k) (inv_nonneg.mpr hz.le)).trans_eq (by ring))
  obtain ⟨mLimit,hLim⟩ := cauchySeq_tendsto_of_complete hCau
  have hImLimit : 0 ≤ mLimit.im := ge_of_tendsto' ((Complex.continuous_im.tendsto mLimit).comp hLim)
    (fun k => (hIm k).le)
  have hTLim : Tendsto (fun k => T (m k)) atTop (𝓝 (T mLimit)) := by
    have hη (a : ℂ) (ha : 0 ≤ a.im) : z.im ≤ (scalarSpectralArgument z t a).im :=
      scalarSpectralArgument_im_ge z ht ha
    have hEst (k : ℕ) : ‖T (m k)-T mLimit‖ ≤ (t/z.im^2)*‖m k-mLimit‖ := by
      have h := norm_spectralMeasureStieltjes_sub_le_inv_heights μ
        (hZ _ (hIm k).le) (hZ _ hImLimit)
      rw [norm_scalarSpectralArgument_sub z ht] at h
      refine h.trans ?_
      have hp : z.im^2 ≤ (scalarSpectralArgument z t (m k)).im*
          (scalarSpectralArgument z t mLimit).im := by
        rw [pow_two]
        exact mul_le_mul (hη _ (hIm k).le) (hη _ hImLimit) hz.le (hZ (m k) (hIm k).le).le
      exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hz) hp).trans_eq (by ring)
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hNLim : Tendsto (fun k => ‖m k-mLimit‖) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp hLim).congr (fun k => dist_eq_norm _ _)
    have hB : Tendsto (fun k => (t/z.im^2)*‖m k-mLimit‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hNLim.const_mul (t/z.im^2)
    simp only [dist_eq_norm]
    exact squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) (Eventually.of_forall hEst) hB
  have hNextLim : Tendsto (fun k => T (m k)) atTop (𝓝 mLimit) := by
    refine (hLim.comp (tendsto_add_atTop_nat 1)).congr ?_
    intro k
    exact (hNext k).symm
  have hFix : T mLimit=mLimit := tendsto_nhds_unique hTLim hNextLim
  have hMpos : 0 < mLimit.im := hFix ▸ hT _ hImLimit
  refine ⟨mLimit,⟨hMpos,hFix⟩,?_⟩
  rintro u ⟨hu,huEq⟩
  have hUf : T u=u := huEq
  have h := normalizedScalarDifference_fixedMap_le μ hz ht hu hMpos
    (hUf ▸ hBound u hu.le) (hFix ▸ hBound mLimit hMpos.le)
  change normalizedScalarDifference (T u) (T mLimit) ≤ κ*normalizedScalarDifference u mLimit at h
  rw [hUf,hFix] at h
  by_contra hne
  have hp : 0 < normalizedScalarDifference u mLimit := div_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (mul_pos (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 hMpos))
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_left hp hκ)

/-- The physical scalar solution for a possibly continuous starting spectrum. -/
def freeSpectralMeasureStieltjes (μ : Measure ℝ) (t : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃! m : ℂ, 0 < m.im ∧ spectralMeasureStieltjes μ (z+(t : ℂ)*m)=m then
    Classical.choose h.exists
  else 0

theorem freeSpectralMeasureStieltjes_spec (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 < z.im) :
    let m := freeSpectralMeasureStieltjes μ t z
    0 < m.im ∧ spectralMeasureStieltjes μ (z+(t : ℂ)*m)=m := by
  intro m
  have h := spectralMeasure_freeStieltjes_existsUnique μ ht hz
  change 0 < (freeSpectralMeasureStieltjes μ t z).im ∧
    spectralMeasureStieltjes μ (z+(t : ℂ)*freeSpectralMeasureStieltjes μ t z) =
      freeSpectralMeasureStieltjes μ t z
  unfold freeSpectralMeasureStieltjes
  rw [dite_eq_left h]
  exact Classical.choose_spec h.exists

/-- Starting at zero variance time recovers the original transform. -/
theorem freeSpectralMeasureStieltjes_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {z : ℂ} (hz : 0 < z.im) :
    freeSpectralMeasureStieltjes μ 0 z = spectralMeasureStieltjes μ z := by
  have h := (freeSpectralMeasureStieltjes_spec μ (t := 0) le_rfl hz).2
  simpa only [Complex.ofReal_zero,zero_mul,add_zero] using h.symm

end LevyProbe
