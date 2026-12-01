module

public import EntryLaw.SmallAlphaConditioning
public import Local.TraceConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Imaginary diagonal moments and high-probability minor bounds for Section 8. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace LevyProbe

def imaginaryPower (r : ℝ) (z : ℂ) : ℝ := (max z.im 0)^r

private theorem lipschitzWith_im_smallAlpha : LipschitzWith 1 Complex.im :=
  lipschitzWith_iff_norm_sub_le.2 fun z w => by
    simpa only [Real.norm_eq_abs, ← Complex.sub_im, NNReal.coe_one, one_mul] using
      Complex.abs_im_le_norm (z-w)

private theorem lipschitzWith_positive_im : LipschitzWith 1 (fun z : ℂ => max z.im 0) :=
  lipschitzWith_im_smallAlpha.max_const 0

private theorem lipschitzWith_shifted_imaginaryPower {r d : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hd : 0 < d) :
    LipschitzWith (r*d^(r-1)).toNNReal (fun z : ℂ => (max z.im 0+d)^r-d^r) := by
  let L := (r*d^(r-1)).toNNReal
  have hL : (L : ℝ) = r*d^(r-1) := Real.coe_toNNReal _ (by positivity)
  have hDer (x : ℝ) (hx : x ∈ Ici d) :
      HasDerivWithinAt (fun y : ℝ => y^r) (r*x^(r-1)) (Ici d) x :=
    (Real.hasDerivAt_rpow_const (Or.inl (hd.trans_le hx).ne')).hasDerivWithinAt
  have hBound (x : ℝ) (hx : x ∈ Ici d) : ‖r*x^(r-1)‖₊ ≤ L := by
    apply NNReal.coe_le_coe.1
    rw [coe_nnNorm, hL, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr.le (Real.rpow_nonneg (hd.le.trans hx) _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hx (sub_nonpos.mpr hr₁)) hr.le
  have hPow := (convex_Ici d).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hDer hBound
  apply lipschitzWith_iff_norm_sub_le.2
  intro z w
  have hz : max z.im 0+d ∈ Ici d := le_add_of_nonneg_left (le_max_right _ _)
  have hw : max w.im 0+d ∈ Ici d := le_add_of_nonneg_left (le_max_right _ _)
  have h := (lipschitzOnWith_iff_norm_sub_le.1 hPow) hz hw
  simp only [sub_sub_sub_cancel_right] at ⊢
  rw [add_sub_add_right_eq_sub] at h
  exact h.trans
    (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one,one_mul] using
      lipschitzWith_positive_im.norm_sub_le z w) L.coe_nonneg)

private theorem lipschitzWith_clipped_imaginaryPower {r η : ℝ} (hr : 1 ≤ r) (hη : 0 < η) :
    LipschitzWith (r*(η⁻¹)^(r-1)).toNNReal (fun z : ℂ => (min (max z.im 0) η⁻¹)^r) := by
  let L := (r*(η⁻¹)^(r-1)).toNNReal
  have hL : (L : ℝ) = r*(η⁻¹)^(r-1) := Real.coe_toNNReal _ (by positivity)
  have hDer (x : ℝ) (_ : x ∈ Icc 0 η⁻¹) :
      HasDerivWithinAt (fun y : ℝ => y^r) (r*x^(r-1)) (Icc 0 η⁻¹) x :=
    (Real.hasDerivAt_rpow_const (Or.inr hr)).hasDerivWithinAt
  have hBound (x : ℝ) (hx : x ∈ Icc 0 η⁻¹) : ‖r*x^(r-1)‖₊ ≤ L := by
    apply NNReal.coe_le_coe.1
    have hr₀ : 0 ≤ r := zero_le_one.trans hr
    rw [coe_nnNorm, hL, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr₀ (Real.rpow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.mpr hr)) hr₀
  have hPow := (convex_Icc (0 : ℝ) η⁻¹).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hDer hBound
  have hClip := lipschitzWith_positive_im.min_const η⁻¹
  apply lipschitzWith_iff_norm_sub_le.2
  intro z w
  have hMem (x : ℂ) : min (max x.im 0) η⁻¹ ∈ Icc 0 η⁻¹ :=
    ⟨le_min (le_max_right _ _) (inv_nonneg.mpr hη.le), min_le_right _ _⟩
  exact ((lipschitzOnWith_iff_norm_sub_le.1 hPow) (hMem z) (hMem w)).trans
    (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one,one_mul] using hClip.norm_sub_le z w) L.coe_nonneg)

private theorem imaginaryPower_approximate {r d : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hd : 0 < d)
    (z : ℂ) : |imaginaryPower r z - ((max z.im 0+d)^r-d^r)| ≤ d^r := by
  let x := max z.im 0
  have hx : 0 ≤ x := le_max_right _ _
  have hHi : (x+d)^r ≤ x^r+d^r := Real.rpow_add_le_add_rpow hx hd.le hr.le hr₁
  have hLo : x^r ≤ (x+d)^r := Real.rpow_le_rpow hx (le_add_of_nonneg_right hd.le) hr.le
  exact abs_le.2 (by dsimp only [imaginaryPower,x] at hHi hLo ⊢; constructor <;> linarith)

private theorem imaginaryPower_eq_clipped {n : ℕ} (x : UpperEntries n) (j : Fin n)
    (E : ℝ) {η r : ℝ} (hη : 0 < η) :
    imaginaryPower r (diagonalResolvent x j E η) = (min (max (diagonalResolvent x j E η).im 0) η⁻¹)^r := by
  have him := diagonalResolvent_im_pos x j E η hη
  have hBound := (Complex.im_le_norm (diagonalResolvent x j E η)).trans (norm_diagonalResolvent_le_inv x j E η hη)
  simp only [imaginaryPower, max_eq_left him.le, min_eq_left (by simpa only [one_div] using hBound)]

private theorem integrable_diagonalImaginaryPower {n : ℕ} (P : Measure (UpperEntries n))
    [IsFiniteMeasure P] (i : Fin n) (E : ℝ) {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) :
    Integrable (fun x => imaginaryPower r (diagonalResolvent x i E η)) P := by
  refine (integrable_const ((η⁻¹)^r)).mono' ?_ (ae_of_all _ fun x => ?_)
  · dsimp only [imaginaryPower]
    have h := (continuous_resolventEntry i i E η hη.ne').measurable
    have hPow : Measurable (fun y : ℝ => y^r) := by fun_prop
    exact (hPow.comp ((Complex.continuous_im.measurable.comp h).max measurable_const)).aestronglyMeasurable
  · have him := diagonalResolvent_im_pos x i E η hη
    have hBound := (Complex.im_le_norm (diagonalResolvent x i E η)).trans (norm_diagonalResolvent_le_inv x i E η hη)
    rw [imaginaryPower, max_eq_left him.le, Real.norm_of_nonneg (Real.rpow_nonneg him.le _)]
    exact Real.rpow_le_rpow him.le (by simpa only [one_div] using hBound) hr

private theorem integrable_diagonalTestAverage_imaginaryPower {n : ℕ} (P : Measure (UpperEntries n))
    [IsFiniteMeasure P] (E : ℝ) {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) :
    Integrable (fun x => diagonalTestAverage x E η (imaginaryPower r)) P := by
  unfold diagonalTestAverage
  exact (integrable_finsetSum _ (fun j _ => integrable_diagonalImaginaryPower P j E hη hr)).div_const _

private theorem measureReal_diagonalTestAverage_log_tail {n : ℕ} (hn : 0 < n) (hLog : 0 ≤ Real.log n)
    (μ : UpperIndex n → Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)] (E : ℝ) {η : ℝ} (hη : 0 < η)
    {f : ℂ → ℝ} {L : ℝ≥0} (hL : 0 < L) (hf : LipschitzWith L f) :
    (Measure.pi μ).real {x | (L : ℝ)*Real.log n/(Real.sqrt n*η) ≤
      |diagonalTestAverage x E η f - (∫ y, diagonalTestAverage y E η f ∂Measure.pi μ)|} ≤
      2*Real.exp (-(Real.log n)^2/8) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL' : 0 < (L : ℝ) := hL
  have hS := Real.sqrt_pos.mpr hn'
  let t := (L : ℝ)*Real.log n/(Real.sqrt n*η)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hL'.le hLog) (mul_nonneg hS.le hη.le)
  have h := measureReal_abs_diagonalTestAverage_sub_integral_le_of_upper_product hn μ E η hη hL hf ht
  have hExp : -(n : ℝ)*η^2*t^2/(8*(L : ℝ)^2) = -(Real.log n)^2/8 := by
    dsimp only [t]
    rw [div_pow, mul_pow (Real.sqrt (n : ℝ)), Real.sq_sqrt hn'.le]
    field_simp [hη.ne', hn'.ne', hL'.ne']
  simpa only [hExp] using h


private theorem diagonalTestAverage_dist_le_of_pointwise {n : ℕ} (hn : 0 < n)
    {x : UpperEntries n} {E η c : ℝ} {f g : ℂ → ℝ}
    (h : ∀ j : Fin n, |f (diagonalResolvent x j E η)-g (diagonalResolvent x j E η)| ≤ c) :
    |diagonalTestAverage x E η f-diagonalTestAverage x E η g| ≤ c := by
  have hNr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [diagonalTestAverage, diagonalTestAverage, ← sub_div, abs_div, abs_of_pos hNr, ← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ j, |f (diagonalResolvent x j E η)-g (diagonalResolvent x j E η)|)/(n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNr.le
    _ ≤ (∑ _j : Fin n, c)/(n : ℝ) := div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => h j) hNr.le
    _ = c := by simp [nsmul_eq_mul,hNr.ne']

/-- Section 8 imaginary diagonal powers concentrate at any fixed tolerance
throughout the height range, with an explicit log-squared exceptional probability. -/
theorem eventually_diagonalImaginaryPower_concentration {r ϖ e : ℝ} (hr : 0 < r)
    (hϖ : ϖ < 1/2) (hϖr : ϖ*r < 1/2) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ μ : UpperIndex n → Measure ℝ, ∀ [∀ a, IsProbabilityMeasure (μ a)],
      ∀ E η : ℝ, 0 < η → (n : ℝ)^(-ϖ) ≤ η →
      (Measure.pi μ).real {x | e ≤ |diagonalTestAverage x E η (imaginaryPower r) -
        (∫ y, diagonalTestAverage y E η (imaginaryPower r) ∂Measure.pi μ)|} ≤
      2*Real.exp (-(Real.log n)^2/8) := by
  by_cases hr₁ : r ≤ 1
  · let d := (e/4)^r⁻¹
    let f (z : ℂ) := (max z.im 0+d)^r-d^r
    let L := (r*d^(r-1)).toNNReal
    have hd : 0 < d := by dsimp only [d]; positivity
    have hf : LipschitzWith L f := lipschitzWith_shifted_imaginaryPower hr hr₁ hd
    have hLr : (L : ℝ) = r*d^(r-1) := Real.coe_toNNReal _ (by positivity)
    have hLr₀ : 0 < (L : ℝ) := hLr.symm ▸ mul_pos hr (Real.rpow_pos_of_pos hd _)
    have hL : 0 < L := hLr₀
    have hdPow : d^r = e/4 := by
      dsimp only [d]
      rw [← Real.rpow_mul (by positivity : 0 ≤ e/4), inv_mul_cancel₀ hr.ne', Real.rpow_one]
    filter_upwards [eventually_denominatorGaussian_scale_le 1 hϖ (show 0 < (e/2)/(L : ℝ) by positivity),
      eventually_ge_atTop (1 : ℕ)] with n hScale hn
    intro μ hμ E η hη hHeight
    let P := Measure.pi μ
    let F (x : UpperEntries n) := diagonalTestAverage x E η (imaginaryPower r)
    let G (x : UpperEntries n) := diagonalTestAverage x E η f
    have hn' : 0 < n := Nat.succ_le_iff.mp hn
    have hD (x : UpperEntries n) : |F x-G x| ≤ e/4 :=
      diagonalTestAverage_dist_le_of_pointwise hn' fun j =>
        (imaginaryPower_approximate hr hr₁ hd (diagonalResolvent x j E η)).trans_eq hdPow
    have hFI : Integrable F P := integrable_diagonalTestAverage_imaginaryPower P E hη hr.le
    have hGM : Measurable G := measurable_diagonalTestAverage (n := n) E η hη.ne' hf.continuous.measurable
    have hGI : Integrable G P := by
      have hDom : Integrable (fun x => ‖F x‖+e/4) P := hFI.norm.add (integrable_const _)
      refine hDom.mono' hGM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      have hh : ‖G x-F x‖ ≤ e/4 := by simpa only [Real.norm_eq_abs, abs_sub_comm] using hD x
      have h := norm_add_le (G x-F x) (F x)
      rw [sub_add_cancel] at h
      exact h.trans ((add_le_add_left hh _).trans_eq (add_comm _ _))
    have hID : |(∫ x, F x ∂P)-(∫ x, G x ∂P)| ≤ e/4 := by
      rw [← integral_sub hFI hGI]
      refine abs_integral_le_integral_abs.trans ?_
      calc
        _ ≤ ∫ _x : UpperEntries n, e/4 ∂P := integral_mono (hFI.sub hGI).abs (integrable_const _) hD
        _ = _ := by simp
    have hScale' : (L : ℝ)*Real.log n/(Real.sqrt n*η) ≤ e/2 := by
      have h := hScale η hη hHeight
      rw [pow_one] at h
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left h hLr₀.le).trans_eq (by field_simp [hLr₀.ne'])
    have hSub : {x | e ≤ |F x-(∫ y, F y ∂P)|} ⊆
        {x | (L : ℝ)*Real.log n/(Real.sqrt n*η) ≤ |G x-(∫ y, G y ∂P)|} := by
      intro x hx
      have hTri : |F x-(∫ y, F y ∂P)| ≤ |F x-G x|+|G x-(∫ y, G y ∂P)|+
          |(∫ y, G y ∂P)-(∫ y, F y ∂P)| := by
        rw [show F x-(∫ y, F y ∂P) = (F x-G x)+(G x-(∫ y, G y ∂P))+
          ((∫ y, G y ∂P)-(∫ y, F y ∂P)) by ring]
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      rw [abs_sub_comm (∫ y, G y ∂P)] at hTri
      have hh := (show e ≤ |F x-(∫ y, F y ∂P)| from hx).trans hTri
      exact hScale'.trans (by linarith only [hh,hD x,hID])
    exact (measureReal_mono hSub).trans
      (measureReal_diagonalTestAverage_log_tail hn' (Real.log_nonneg (Nat.one_le_cast.mpr hn')) μ E hη hL hf)
  · have hr₁' : 1 ≤ r := (lt_of_not_ge hr₁).le
    filter_upwards [eventually_denominatorGaussian_scale_le 1 hϖr (show 0 < e/r by positivity),
      eventually_ge_atTop (1 : ℕ)] with n hScale hn
    intro μ hμ E η hη hHeight
    let f (z : ℂ) := (min (max z.im 0) η⁻¹)^r
    let L := (r*(η⁻¹)^(r-1)).toNNReal
    have hf : LipschitzWith L f := lipschitzWith_clipped_imaginaryPower hr₁' hη
    have hLr : (L : ℝ) = r*(η⁻¹)^(r-1) := Real.coe_toNNReal _ (by positivity)
    have hLr₀ : 0 < (L : ℝ) := hLr.symm ▸ mul_pos hr (Real.rpow_pos_of_pos (inv_pos.mpr hη) _)
    have hL : 0 < L := hLr₀
    have hn' : 0 < n := Nat.succ_le_iff.mp hn
    have hNr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
    have hWeighted : (n : ℝ)^(-(ϖ*r)) ≤ η^r := by
      rw [show -(ϖ*r) = -ϖ*r by ring, Real.rpow_mul hNr.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hNr.le _) hHeight hr.le
    have hT := hScale (η^r) (Real.rpow_pos_of_pos hη _) hWeighted
    rw [pow_one] at hT
    have hWeight : (L : ℝ)*Real.log n/(Real.sqrt n*η) ≤ e := by
      calc
        _ = r*(Real.log n/(Real.sqrt n*η^r)) := by
          rw [hLr, Real.inv_rpow hη.le]
          have heq : η^(r-1)*η = η^r := by
            simpa only [sub_add_cancel, Real.rpow_one] using (Real.rpow_add hη (r-1) 1).symm
          have hS := Real.sqrt_pos.mpr hNr
          have hPow := Real.rpow_pos_of_pos hη (r-1)
          rw [← heq]
          field_simp [hη.ne', hS.ne', hPow.ne']
        _ ≤ r*(e/r) := mul_le_mul_of_nonneg_left hT hr.le
        _ = _ := by field_simp [hr.ne']
    have hEq (x : UpperEntries n) : diagonalTestAverage x E η (imaginaryPower r) = diagonalTestAverage x E η f := by
      unfold diagonalTestAverage
      congr 1
      exact Finset.sum_congr rfl fun j _ => imaginaryPower_eq_clipped x j E hη
    have hSub : {x : UpperEntries n | e ≤ |diagonalTestAverage x E η (imaginaryPower r) -
        (∫ y, diagonalTestAverage y E η (imaginaryPower r) ∂Measure.pi μ)|} ⊆
        {x : UpperEntries n | (L : ℝ)*Real.log n/(Real.sqrt n*η) ≤ |diagonalTestAverage x E η f -
          (∫ y, diagonalTestAverage y E η f ∂Measure.pi μ)|} := by
      intro x hx
      change e ≤ |diagonalTestAverage x E η (imaginaryPower r) -
        (∫ y, diagonalTestAverage y E η (imaginaryPower r) ∂Measure.pi μ)| at hx
      simp_rw [hEq] at hx
      exact hWeight.trans hx
    exact (measureReal_mono hSub).trans
      (measureReal_diagonalTestAverage_log_tail hn' (Real.log_nonneg (Nat.one_le_cast.mpr hn')) μ E hη hL hf)


private theorem rpow_sub_rpow_le_dist_rpow {r a b : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |a^r-b^r| ≤ |a-b|^r := by
  have hOne {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) : |x^r-y^r| ≤ |x-y|^r := by
    have hpos := sub_nonneg.mpr hxy
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hxy hr.le)), abs_of_nonneg hpos]
    apply sub_le_iff_le_add.mpr
    have hh := Real.rpow_add_le_add_rpow hy hpos hr.le hr₁
    rw [add_comm y (x-y), sub_add_cancel] at hh
    exact hh.trans_eq (add_comm _ _)
  rcases le_total b a with hab | hba
  · exact hOne hb hab
  · simpa only [abs_sub_comm b a, abs_sub_comm (b^r) (a^r)] using hOne ha hba

private theorem abs_diagonalTestAverage_sub_le_sum {n : ℕ} (hn : 0 < n)
    (x y : UpperEntries n) (E η : ℝ) (f : ℂ → ℝ) :
    |diagonalTestAverage x E η f-diagonalTestAverage y E η f| ≤
      (∑ j, |f (diagonalResolvent x j E η)-f (diagonalResolvent y j E η)|)/(n : ℝ) := by
  have hNr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [diagonalTestAverage, diagonalTestAverage, ← sub_div, abs_div, abs_of_pos hNr, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNr.le

/-- The average imaginary power on the zero-pivot active covariance differs
from the full average by a vanishing rank error at the Section 8 heights. -/
theorem eventually_cavityCovariance_diagonalPower_rank_le {r ϖ e : ℝ} (hr : 0 < r)
    (hϖ : ϖ < 1/2) (hϖr : ϖ*r < 1/2) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : UpperEntries n) (i : Fin n) (E η : ℝ), 0 < η →
      (n : ℝ)^(-ϖ) ≤ η →
      |diagonalTestAverage x E η (imaginaryPower r) -
        (∑ j, (cavityCovariance x i E η j j)^r)/(n : ℝ)| ≤ e := by
  have hChoose : 0 < (e/8)^(1/r) := by positivity
  have hChoose' : 0 < e/(2*(4*r+1)) := by positivity
  filter_upwards [eventually_denominatorGaussian_scale_le 0 hϖ hChoose,
    eventually_denominatorGaussian_scale_le 0 hϖr hChoose', eventually_ge_atTop (1 : ℕ)]
    with n hS hSr hn
  intro x i E η hη hHeight
  let P := zeroSites x {i}
  let m (y : UpperEntries n) := diagonalTestAverage y E η (imaginaryPower r)
  let A := cavityCovariance x i E η
  have hn' : 0 < n := Nat.succ_le_iff.mp hn
  have hNr := (Nat.cast_pos.mpr hn' : 0 < (n : ℝ))
  have hN₁ := (Nat.one_le_cast.mpr hn' : 1 ≤ (n : ℝ))
  have hSqrt : Real.sqrt n ≤ (n : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr hN₁)
  have hηr : 0 < η^r := Real.rpow_pos_of_pos hη _
  have hWeighted : (n : ℝ)^(-(ϖ*r)) ≤ η^r := by
    rw [show -(ϖ*r) = -ϖ*r by ring, Real.rpow_mul hNr.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hNr.le _) hHeight hr.le
  have hWr := hSr (η^r) hηr hWeighted
  rw [pow_zero] at hWr
  have hδr : 1/((n : ℝ)*η^r) ≤ e/(2*(4*r+1)) :=
    (one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr hNr) hηr)
      (mul_le_mul_of_nonneg_right hSqrt hηr.le)).trans hWr
  have hOmit : |m P - (∑ j, (A j j)^r)/(n : ℝ)| ≤ 1/((n : ℝ)*η^r) := by
    have hEq : m P-(∑ j, (A j j)^r)/(n : ℝ) =
        imaginaryPower r (diagonalResolvent P i E η)/(n : ℝ) := by
      dsimp only [m,diagonalTestAverage]
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun j : Fin n => imaginaryPower r (diagonalResolvent P j E η)) i,
        Fintype.sum_eq_add_sum_subtype_ne (fun j : Fin n => (A j j)^r) i]
      have hi : A i i = 0 := by simp [A,cavityCovariance,frozenCavityCovariance]
      have hTerm (j : {j : Fin n // j ≠ i}) : (A j j)^r = imaginaryPower r (diagonalResolvent P j E η) := by
        have hj : 0 ≤ (resolventEntry (zeroSites x {i}) j j E η).im :=
          (diagonalResolvent_im_pos P j E η hη).le
        simp [A,P,cavityCovariance,frozenCavityCovariance,j.property,imaginaryPower,
          diagonalResolvent,max_eq_left hj]
      simp only [hi,Real.zero_rpow hr.ne',zero_add,hTerm]
      ring
    have hnon : 0 ≤ imaginaryPower r (diagonalResolvent P i E η)/(n : ℝ) :=
      div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) hNr.le
    rw [hEq,abs_of_nonneg hnon]
    have hcap : (diagonalResolvent P i E η).im ≤ η⁻¹ :=
      (Complex.im_le_norm _).trans (by simpa only [one_div] using norm_diagonalResolvent_le_inv P i E η hη)
    have hBound : imaginaryPower r (diagonalResolvent P i E η) ≤ (η⁻¹)^r :=
      Real.rpow_le_rpow (le_max_right _ _) (max_le hcap (inv_nonneg.mpr hη.le)) hr.le
    exact (div_le_div_of_nonneg_right hBound hNr.le).trans_eq (by rw [Real.inv_rpow hη.le]; ring)
  have hTri := abs_sub_le (m x) (m P) ((∑ j, (A j j)^r)/(n : ℝ))
  change |m x-(∑ j, (A j j)^r)/(n : ℝ)| ≤ e
  have hRank : |m x-m P| ≤ e/2 := by
    refine (abs_diagonalTestAverage_sub_le_sum hn' x P E η (imaginaryPower r)).trans ?_
    by_cases hr₁ : r ≤ 1
    · have hTerm (j : Fin n) :
          |imaginaryPower r (diagonalResolvent x j E η)-imaginaryPower r (diagonalResolvent P j E η)| ≤
          ‖diagonalResolvent x j E η-diagonalResolvent P j E η‖^r := by
        refine (rpow_sub_rpow_le_dist_rpow hr hr₁ (le_max_right _ _) (le_max_right _ _)).trans ?_
        apply Real.rpow_le_rpow (abs_nonneg _) _ hr.le
        simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul] using
          lipschitzWith_positive_im.norm_sub_le (diagonalResolvent x j E η) (diagonalResolvent P j E η)
      refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hTerm j) hNr.le).trans
        ((average_rpow_diagonal_zeroSite_sub_le x i E η r hη hr hr₁).trans ?_)
      have h := hS η hη hHeight
      rw [pow_zero] at h
      have hh : 1/((n : ℝ)*η) ≤ (e/8)^(1/r) :=
        (one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr hNr) hη)
          (mul_le_mul_of_nonneg_right hSqrt hη.le)).trans h
      have hs : (1/((n : ℝ)*η))^r ≤ e/8 := by
        have ht := Real.rpow_le_rpow (by positivity) hh hr.le
        rw [← Real.rpow_mul (by positivity : 0 ≤ e/8), one_div_mul_cancel hr.ne', Real.rpow_one] at ht
        exact ht
      calc
        _ = 4*(1/((n : ℝ)*η))^r := by rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1)
            (mul_nonneg hNr.le hη.le), Real.one_rpow, div_eq_mul_inv, one_div]
        _ ≤ 4*(e/8) := mul_le_mul_of_nonneg_left hs (by norm_num)
        _ = _ := by ring
    · let f (z : ℂ) := (min (max z.im 0) η⁻¹)^r
      let L := (r*(η⁻¹)^(r-1)).toNNReal
      have hL : (L : ℝ) = r*(η⁻¹)^(r-1) := Real.coe_toNNReal _ (by positivity)
      have hf : LipschitzWith L f := lipschitzWith_clipped_imaginaryPower (lt_of_not_ge hr₁).le hη
      have hTerm (j : Fin n) :
          |imaginaryPower r (diagonalResolvent x j E η)-imaginaryPower r (diagonalResolvent P j E η)| ≤
          (L : ℝ)*‖diagonalResolvent x j E η-diagonalResolvent P j E η‖ := by
        rw [imaginaryPower_eq_clipped x j E hη, imaginaryPower_eq_clipped P j E hη, ← Real.norm_eq_abs]
        exact hf.norm_sub_le _ _
      calc
        _ ≤ (∑ j, (L : ℝ)*‖diagonalResolvent x j E η-diagonalResolvent P j E η‖)/(n : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hTerm j) hNr.le
        _ ≤ (L : ℝ)*(4/((n : ℝ)*η)) := by
          rw [← Finset.mul_sum, mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
          simpa only [Real.rpow_one] using average_rpow_diagonal_zeroSite_sub_le x i E η 1 hη zero_lt_one le_rfl
        _ = 4*r*(1/((n : ℝ)*η^r)) := by
          rw [hL, Real.inv_rpow hη.le]
          have heq : η^(r-1)*η = η^r := by
            simpa only [sub_add_cancel, Real.rpow_one] using (Real.rpow_add hη (r-1) 1).symm
          rw [← heq]
          field_simp [hNr.ne', hη.ne', (Real.rpow_pos_of_pos hη (r-1)).ne']
        _ ≤ 4*r*(e/(2*(4*r+1))) := mul_le_mul_of_nonneg_left hδr (by positivity)
        _ ≤ e/2 := by
          have hp : 0 < 4*r+1 := by positivity
          rw [← mul_div_assoc]
          apply (div_le_iff₀ (show 0 < 2*(4*r+1) by positivity)).mpr
          nlinarith only [he]
  have hHalf : 1/((n : ℝ)*η^r) ≤ e/2 := hδr.trans (by
    apply (div_le_iff₀ (show 0 < 2*(4*r+1) by positivity)).mpr
    nlinarith [mul_nonneg he.le hr.le])
  exact hTri.trans ((add_le_add hRank (hOmit.trans hHalf)).trans_eq (by ring))


/-- Transfer the imaginary power concentration from the full matrix to each
active minor. The minor is still normalized by the original size. -/
theorem eventually_cavityCovariance_diagonalPower_concentration {r ϖ e : ℝ} (hr : 0 < r)
    (hϖ : ϖ < 1/2) (hϖr : ϖ*r < 1/2) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ μ : UpperIndex n → Measure ℝ, ∀ [∀ a, IsProbabilityMeasure (μ a)],
      ∀ (i : Fin n) (E η : ℝ), 0 < η → (n : ℝ)^(-ϖ) ≤ η →
      (Measure.pi μ).real {x | e ≤ |(∑ j, (cavityCovariance x i E η j j)^r)/(n : ℝ) -
        (∫ y, diagonalTestAverage y E η (imaginaryPower r) ∂Measure.pi μ)|} ≤
      2*Real.exp (-(Real.log n)^2/8) := by
  have hhalf : 0 < e/2 := by positivity
  filter_upwards [eventually_cavityCovariance_diagonalPower_rank_le hr hϖ hϖr hhalf,
    eventually_diagonalImaginaryPower_concentration hr hϖ hϖr hhalf] with n hRank hConc
  intro μ hμ i E η hη hHeight
  let F (x : UpperEntries n) := diagonalTestAverage x E η (imaginaryPower r)
  let meanF := ∫ y, F y ∂Measure.pi μ
  let M (x : UpperEntries n) := (∑ j, (cavityCovariance x i E η j j)^r)/(n : ℝ)
  have hConc' := hConc μ E η hη hHeight
  have hSub : {x | e ≤ |M x-meanF|} ⊆ {x | e/2 ≤ |F x-meanF|} := by
    intro x hx
    have h₁ : |M x-F x| ≤ e/2 := by
      rw [abs_sub_comm]
      exact hRank x i E η hη hHeight
    have h₂ := abs_sub_le (M x) (F x) meanF
    have h₃ : e ≤ |M x-meanF| := hx
    change e/2 ≤ |F x-meanF|
    linarith only [h₁,h₂,h₃]
  exact (measureReal_mono hSub).trans hConc'

/-- Exchangeability identifies the expected imaginary-power average with any
single diagonal entry under an iid upper-array law. -/
theorem integral_imaginaryPowerAverage_eq_entry {n : ℕ} (i : Fin n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) :
    let P := Measure.pi (fun _ : UpperIndex n => μ)
    (∫ x, diagonalTestAverage x E η (imaginaryPower r) ∂P) =
      ∫ x, ((diagonalResolvent x i E η).im)^r ∂P := by
  let P := Measure.pi (fun _ : UpperIndex n => μ)
  let f (j : Fin n) (x : UpperEntries n) := imaginaryPower r (diagonalResolvent x j E η)
  have hInt (j : Fin n) : Integrable (f j) P := integrable_diagonalImaginaryPower P j E hη hr
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hEq (j : Fin n) : ∫ x, f j x ∂P = ∫ x, f i x ∂P := by
    let σ := Equiv.swap j i
    have hσ := measurePreserving_permuteUpper σ μ
    have hComp : ∫ x, f j (permuteUpper σ x) ∂P = ∫ x, f j x ∂P := by
      have hInt' : Integrable (f j) (P.map (permuteUpper σ)) := by
        rw [hσ.map_eq]
        exact hInt j
      rw [← integral_map hσ.measurable.aemeasurable hInt'.aestronglyMeasurable, hσ.map_eq]
    rw [← hComp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      have hσj : σ j = i := Equiv.swap_apply_left j i
      simp only [f, diagonalResolvent, resolventEntry_permuteUpper σ _ _ _ E η hη.ne', hσj]
  change (∫ x, diagonalTestAverage x E η (imaginaryPower r) ∂P) = _
  unfold diagonalTestAverage
  rw [integral_div, integral_finsetSum _ (fun j _ => hInt j)]
  change (∑ j, ∫ x, f j x ∂P)/(n : ℝ) = _
  simp_rw [hEq]
  rw [Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hN.ne']
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [f,imaginaryPower,max_eq_left (diagonalResolvent_im_pos x i E η hη).le]


private theorem integrable_diagonalIm_rpow {n : ℕ} (P : Measure (UpperEntries n))
    [IsFiniteMeasure P] (i : Fin n) (E : ℝ) {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) :
    Integrable (fun x => ((diagonalResolvent x i E η).im)^r) P := by
  refine (integrable_diagonalImaginaryPower P i E hη hr).congr ?_
  exact ae_of_all _ fun x => by
    simp only [imaginaryPower,max_eq_left (diagonalResolvent_im_pos x i E η hη).le]

/-- The positive fractional diagonal mean supplies a lower bound on the first
moment by concavity of positive fractional powers. -/
theorem lower_integral_diagonalIm_of_fractional {n : ℕ} (P : Measure (UpperEntries n))
    [IsProbabilityMeasure P] (i : Fin n) (E : ℝ) {η β ε : ℝ} (hη : 0 < η) (hβ : 0 < β)
    (hβ₁ : β ≤ 1) (hε : 0 ≤ ε)
    (hm : ε ≤ ∫ x, ((diagonalResolvent x i E η).im)^β ∂P) :
    ε^(1/β) ≤ ∫ x, (diagonalResolvent x i E η).im ∂P := by
  let d (x : UpperEntries n) := (diagonalResolvent x i E η).im
  have hD : ∀ x, 0 ≤ d x := fun x => (diagonalResolvent_im_pos x i E η hη).le
  have hDI : Integrable d P := by
    simpa only [d, Real.rpow_one] using integrable_diagonalIm_rpow P i E hη (r := 1) zero_le_one
  have hPowI : Integrable ((fun y : ℝ => y^β) ∘ d) P := integrable_diagonalIm_rpow P i E hη hβ.le
  have hJ := (Real.concaveOn_rpow hβ.le hβ₁).le_map_integral (Real.continuous_rpow_const hβ.le).continuousOn
    isClosed_Ici (ae_of_all _ hD) hDI hPowI
  have hh := Real.rpow_le_rpow hε (hm.trans hJ) (one_div_pos.mpr hβ).le
  rw [← Real.rpow_mul (integral_nonneg hD), mul_one_div_cancel hβ.ne', Real.rpow_one] at hh
  exact hh

/-- Any positive diagonal moment up to order two is bounded by the
corresponding power of the assumed second norm moment. -/
theorem integral_diagonalIm_rpow_le_second {n : ℕ} (P : Measure (UpperEntries n))
    [IsProbabilityMeasure P] (i : Fin n) (E : ℝ) {η r K : ℝ} (hη : 0 < η)
    (hr : 0 < r) (hr₂ : r ≤ 2) (hM : (∫ x, ‖diagonalResolvent x i E η‖^2 ∂P) ≤ K) :
    (∫ x, ((diagonalResolvent x i E η).im)^r ∂P) ≤ K^(r/2) := by
  let d (x : UpperEntries n) := (diagonalResolvent x i E η).im
  let q (x : UpperEntries n) := (d x)^2
  have hD : ∀ x, 0 ≤ d x := fun x => (diagonalResolvent_im_pos x i E η hη).le
  have hQ₀ : ∀ x, 0 ≤ q x := fun x => sq_nonneg _
  have hI : Integrable q P := by
    simpa only [q,d,Real.rpow_two] using integrable_diagonalIm_rpow P i E hη (r := 2) (by norm_num)
  have hZ : Integrable (fun x => ‖diagonalResolvent x i E η‖^2) P := by
    refine (integrable_const ((1/η)^2)).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (((continuous_resolventEntry i i E η hη.ne').norm).pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_diagonalResolvent_le_inv x i E η hη) _
  have hQ : (∫ x, q x ∂P) ≤ K := (integral_mono hI hZ fun x =>
    pow_le_pow_left₀ (hD x) (Complex.im_le_norm _) _).trans hM
  have hExp : 0 ≤ r/2 := by positivity
  have hRepr (x : UpperEntries n) : (q x)^(r/2) = (d x)^r := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hD x)]
    congr 1
    norm_num
    ring
  have hPower : Integrable ((fun y : ℝ => y^(r/2)) ∘ q) P := by
    refine (integrable_diagonalIm_rpow P i E hη hr.le).congr (ae_of_all _ fun x => ?_)
    exact (hRepr x).symm
  have hJ := (Real.concaveOn_rpow hExp (by linarith : r/2 ≤ 1)).le_map_integral
    (Real.continuous_rpow_const hExp).continuousOn isClosed_Ici (ae_of_all _ hQ₀) hI hPower
  calc
    _ = ∫ x, (q x)^(r/2) ∂P := integral_congr_ae (ae_of_all _ fun x => (hRepr x).symm)
    _ ≤ (∫ x, q x ∂P)^(r/2) := hJ
    _ ≤ K^(r/2) := Real.rpow_le_rpow (integral_nonneg hQ₀) hQ hExp


/-- The simultaneous fractional, first, and higher normalized imaginary
moments required for the two §8 Gaussian estimates. -/
def smallAlphaMinorGood {n : ℕ} (β r ε : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ε/2 ≤ (∑ j, (A j j)^β)/(n : ℝ) ∧
  ε^(1/β)/2 ≤ A.trace/(n : ℝ) ∧
  A.trace/(n : ℝ) ≤ (ε⁻¹)^(1/2 : ℝ)+1 ∧
  (∑ j, (A j j)^r)/(n : ℝ) ≤ (ε⁻¹)^(r/2)+1

theorem measurableSet_smallAlphaMinorGood {n : ℕ} (β r ε : ℝ) :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | smallAlphaMinorGood β r ε A} := by
  have hD (j : Fin n) : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ => A j j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply j)
  have hPow (u : ℝ) : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ => (∑ j, (A j j)^u)/(n : ℝ)) := by
    apply Measurable.div_const
    exact Finset.measurable_fun_sum _ fun j _ => (show Measurable (fun y : ℝ => y^u) by fun_prop).comp (hD j)
  have hTrace : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ => A.trace/(n : ℝ)) := by
    unfold Matrix.trace
    exact (Finset.measurable_fun_sum _ (fun j _ => hD j)).div_const _
  exact (measurableSet_le measurable_const (hPow β)).inter
    ((measurableSet_le measurable_const hTrace).inter
      ((measurableSet_le hTrace measurable_const).inter (measurableSet_le (hPow r) measurable_const)))

/-- The actual removal minor satisfies the Gaussian covariance hypotheses
outside the three imaginary-moment concentration exceptions. -/
theorem eventually_measureReal_removed_cavityMinor_bad_le {α β r ϖ ε : ℝ}
    (hβ : β ∈ Ioc 0 1) (hr : r ∈ Ioc 0 2) (hϖ : ϖ < 1/2)
    (hϖβ : ϖ*β < 1/2) (hϖr : ϖ*r < 1/2) (hε : 0 < ε)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∀ᶠ n : ℕ in atTop, ∀ (i j : Fin n) (E η : ℝ), 0 < η → (n : ℝ)^(-ϖ) ≤ η →
      ε ≤ (∫ x, ((diagonalResolvent x j E η).im)^β ∂(removedLawAtCutoff p law n)) →
      (∫ x, ‖diagonalResolvent x j E η‖^2 ∂(removedLawAtCutoff p law n)) ≤ ε⁻¹ →
      (removedLawAtCutoff p law n).real {x | ¬smallAlphaMinorGood β r ε (cavityCovariance x i E η)} ≤
        6*Real.exp (-(Real.log n)^2/8) := by
  let e := min 1 (ε^(1/β)/2)
  have he : 0 < e := lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos hε _) (by norm_num))
  filter_upwards [eventually_cavityCovariance_diagonalPower_concentration hβ.1 hϖ hϖβ (show 0 < ε/2 by positivity),
    eventually_cavityCovariance_diagonalPower_concentration (r := 1) zero_lt_one hϖ (by simpa only [mul_one] using hϖ) he,
    eventually_cavityCovariance_diagonalPower_concentration hr.1 hϖ hϖr (e := 1) zero_lt_one]
    with n hB hT hH
  intro i j E η hη hh hMeanB hSecond
  let f := removalEntryValue p n
  let μ := law.joint.map f
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_removalEntryValue p n).aemeasurable).2 inferInstance
  let P := Measure.pi fun _ : UpperIndex n => μ
  have hP : removedLawAtCutoff p law n = P := by
    rw [removedLawAtCutoff_eq_pi_map, ← map_removalEntryValue p law n]
  rw [hP] at hMeanB hSecond ⊢
  let d (x : UpperEntries n) := (diagonalResolvent x j E η).im
  let t := ∫ x, d x ∂P
  let b := ∫ x, (d x)^β ∂P
  let u := ∫ x, (d x)^r ∂P
  have hLowT : ε^(1/β) ≤ t := lower_integral_diagonalIm_of_fractional P j E hη hβ.1 hβ.2 hε.le hMeanB
  have hHighT : t ≤ (ε⁻¹)^(1/2 : ℝ) := by
    simpa only [d,t,Real.rpow_one] using integral_diagonalIm_rpow_le_second P j E hη zero_lt_one (by norm_num) hSecond
  have hHighU : u ≤ (ε⁻¹)^(r/2) := integral_diagonalIm_rpow_le_second P j E hη hr.1 hr.2 hSecond
  let A (x : UpperEntries n) := cavityCovariance x i E η
  let badB : Set (UpperEntries n) := {x | ε/2 ≤ |(∑ k, (A x k k)^β)/(n : ℝ)-b|}
  let badT : Set (UpperEntries n) := {x | e ≤ |(A x).trace/(n : ℝ)-t|}
  let badH : Set (UpperEntries n) := {x | 1 ≤ |(∑ k, (A x k k)^r)/(n : ℝ)-u|}
  have hB' : P.real badB ≤ 2*Real.exp (-(Real.log n)^2/8) := by
    simpa only [badB,A,b,d,integral_imaginaryPowerAverage_eq_entry j μ E hη hβ.1.le] using
      hB (fun _ => μ) i E η hη hh
  have hT' : P.real badT ≤ 2*Real.exp (-(Real.log n)^2/8) := by
    simpa only [badT,A,t,d,integral_imaginaryPowerAverage_eq_entry j μ E hη zero_le_one,
      Real.rpow_one,Matrix.trace,Matrix.diag_apply] using hT (fun _ => μ) i E η hη hh
  have hH' : P.real badH ≤ 2*Real.exp (-(Real.log n)^2/8) := by
    simpa only [badH,A,u,d,integral_imaginaryPowerAverage_eq_entry j μ E hη hr.1.le] using
      hH (fun _ => μ) i E η hη hh
  have hSub : {x : UpperEntries n | ¬smallAlphaMinorGood β r ε (A x)} ⊆ badB ∪ (badT ∪ badH) := by
    intro x hx
    by_contra h
    have hB₀ : |(∑ k, (A x k k)^β)/(n : ℝ)-b| < ε/2 :=
      not_le.mp (fun hB => h (Or.inl hB))
    have hT₀ : |(A x).trace/(n : ℝ)-t| < e := not_le.mp (fun hT => h (Or.inr (Or.inl hT)))
    have hH₀ : |(∑ k, (A x k k)^r)/(n : ℝ)-u| < 1 := not_le.mp (fun hH => h (Or.inr (Or.inr hH)))
    have hB₁ := (abs_lt.mp hB₀).1
    have hT₁ := (abs_lt.mp hT₀).1
    have hT₂ := (abs_lt.mp hT₀).2
    have hH₁ := (abs_lt.mp hH₀).2
    have hεb : ε ≤ b := hMeanB
    have hE1 : e ≤ 1 := min_le_left _ _
    have hE2 : e ≤ ε^(1/β)/2 := min_le_right _ _
    exact hx ⟨by linarith only [hB₁,hεb], by linarith only [hT₁,hLowT,hE2],
      by linarith only [hT₂,hHighT,hE1], by linarith only [hH₁,hHighU]⟩
  calc
    _ ≤ P.real (badB ∪ (badT ∪ badH)) := measureReal_mono hSub
    _ ≤ P.real badB+(P.real badT+P.real badH) :=
      (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
    _ ≤ _ := by linarith only [hB',hT',hH']

end LevyProbe
