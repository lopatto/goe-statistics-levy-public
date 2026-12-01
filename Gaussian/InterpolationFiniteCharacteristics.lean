module

public import Gaussian.DiagonalCharacteristic
public import Gaussian.InterpolationSubordinationComparison
public import Gaussian.MatchedCellsIntegralComparison
public import Gaussian.SpectralMeasurePoissonMass

/-! The matched finite diagonal inherits the physical reference stability, even at tiny times. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- The same exact matching cells control the squared pole sum of the
actual finite diagonal, with a further factor of the internal height. -/
theorem norm_interpolationReference_squaredPoleAverage_sub_le
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {path : ℝ → ℝ} (hPath : Measurable path) (particles : Fin n → ℝ) {L b : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ), |path x-path y| ≤ L*|x-y|)
    (hb : 0 ≤ b) (hRanks : ∀ i ∈ Icc lo hi, |particles i-path i| ≤ b)
    {w : ℂ} (hw : 0 < w.im) (hbw : b+L ≤ w.im/2) :
    let μ := interpolationReferenceMeasure p lo hi path particles
    ‖(n : ℂ)⁻¹*(∑ i, (inversePole particles w i)^2)-
        (∫ x, (spectralCauchyKernel w x)^2 ∂μ)‖ ≤
      (4*(b+L)/w.im^2)*(spectralMeasureStieltjes μ w).im := by
  intro μ
  have hn : 0 < n := Nat.zero_lt_of_lt lo.isLt
  unfold μ interpolationReferenceMeasure
  apply norm_squaredPoleAverage_sub_spectralIntegral_le_of_cells hn _ _
    (interpolationSpectralCell_measureReal_univ hp₀ hp₁ h hPath particles) hw
    (add_nonneg hb hL) hbw
  intro i
  unfold interpolationSpectralCell
  apply Measure.ae_smul_measure
  by_cases hi' : i ∈ Icc lo hi
  · rw [ite_eq_left hi']
    have hI : (i : ℝ) ∈ Icc (lo : ℝ) (hi : ℝ) :=
      ⟨by exact_mod_cast hi'.1,by exact_mod_cast hi'.2⟩
    have hMeas : MeasurableSet {x : ℝ | |particles i-x| ≤ b+L} :=
      measurableSet_le ((continuous_const.sub continuous_id).abs.measurable) measurable_const
    apply (ae_map_iff hPath.aemeasurable hMeas).2
    apply (ae_mem_Icc_and_abs_sub_le_one_interpolationLabelMeasure hp₀ hp₁ hi').mono
    intro x hx
    calc
      |particles i-path x| ≤ |particles i-path i|+|path i-path x| := abs_sub_le _ _ _
      _ ≤ b+L*|(i : ℝ)-x| := add_le_add (hRanks i hi') (hLip _ hI _ hx.1)
      _ ≤ b+L := by
        rw [abs_sub_comm]
        exact add_le_add_right (mul_le_of_le_one_right hL hx.2) b
  · rw [ite_eq_right hi',ae_dirac_eq]
    simpa using add_nonneg hb hL

/-- If the normalized continuous reference has bounded first and second
pole moments in the natural square-root displacement corridor, then the
finite physical diagonal satisfies the needed scalar stability estimates.
The proof uses no lower scale on the positive convolution time. -/
theorem interpolationFiniteCharacteristic_stable_of_reference
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {path : ℝ → ℝ} (hPath : Measurable path) (D : UpperEntries n)
    (hDiag : ∀ i j, i ≠ j → symmetricFill D i j = 0)
    {L b E η s A U c : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) (hη : 0 < η) (hs : 0 < s) (hc : 0 < c)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ), |path x-path y| ≤ L*|x-y|)
    (hRanks : ∀ i ∈ Icc lo hi, |symmetricFill D i i-path i| ≤ b)
    (hbη : b+L ≤ η/2) (hSmall : s*A ≤ 1/4) (hError : 4*(b+L)*U/η ≤ c/8) :
    let d := fun i => symmetricFill D i i
    let z := (E : ℂ)+(η : ℂ)*Complex.I
    let μ := interpolationReferenceMeasure p lo hi path d
    let u := freeSpectralMeasureStieltjes μ s z
    let m := freeStieltjes D s E η
    let w := subordinatePoint D s E η
    c ≤ u.im →
    (∀ v : ℂ, 0 < v.im → |v.re-E| ≤ Real.sqrt s →
      (spectralMeasureStieltjes μ v).im ≤ U ∧ ‖∫ x, (spectralCauchyKernel v x)^2 ∂μ‖ ≤ A) →
    ‖m-u‖ ≤ 4*(b+L)*U/η ∧ c/2 ≤ m.im ∧ m.im ≤ U+c/2 ∧
      characteristicMass d s w ≤ 1 ∧ 1/2 ≤ (characteristicSlope d s w).re := by
  intro d z μ u m w hLower hBounds
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hPath d
  have hn : 0 < n := Nat.zero_lt_of_lt lo.isLt
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let v := z+(s : ℂ)*u
  have hz : z.im = η := by simp [z,Complex.mul_im]
  have hzR : z.re = E := by simp [z,Complex.mul_re]
  have hzP : 0 < z.im := hz ▸ hη
  have hwE : w = z+(s : ℂ)*m := by unfold w z m subordinatePoint; ring
  obtain ⟨hw,hFixed⟩ := stieltjesVector_diagonal_subordinatePoint hn D hDiag hs.le hη
  have hw' : 0 < w.im := hw
  have hFix : stieltjesVector d w = m := hFixed
  have hCharacteristic : characteristic d s w = z := by rw [characteristic,hFix,hwE,add_sub_cancel_right]
  have hDom := mem_closedCharacteristicDomain_of_upper hs hw'
    (by rw [hCharacteristic]; exact hzP)
  have hShiftW : ‖w-z‖ ≤ Real.sqrt s := by
    rw [← hCharacteristic]
    exact norm_sub_characteristic_le_sqrt hs hDom
  have hWu : 0 < u.im ∧ spectralMeasureStieltjes μ v = u :=
    freeSpectralMeasureStieltjes_spec μ hs.le hzP
  have hv : 0 < v.im := by
    change 0 < (z+(s : ℂ)*u).im
    rw [Complex.add_im,Complex.im_ofReal_mul]
    exact add_pos_of_pos_of_nonneg hzP (mul_nonneg hs.le hWu.1.le)
  have hShiftV : ‖v-z‖ ≤ Real.sqrt s := by
    change ‖z+(s : ℂ)*u-z‖ ≤ _
    rw [add_sub_cancel_left]
    exact norm_subordination_shift_le_sqrt μ hs hzP.le hWu.1 hWu.2
  have hWC : |w.re-E| ≤ Real.sqrt s := by
    rw [← hzR,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hShiftW
  have hVC : |v.re-E| ≤ Real.sqrt s := by
    rw [← hzR,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hShiftV
  have hV := hBounds v hv hVC
  have hW := hBounds w hw' hWC
  have hLine (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ‖∫ x, (spectralCauchyKernel (v+(r : ℂ)*(w-v)) x)^2 ∂μ‖ ≤ A := by
    let w' := v+(r : ℂ)*(w-v)
    have hRe : w'.re-E = (1-r)*(v.re-E)+r*(w.re-E) := by
      simp only [w',Complex.add_re,Complex.re_ofReal_mul,Complex.sub_re]
      ring
    have hIm : w'.im = (1-r)*v.im+r*w.im := by
      simp only [w',Complex.add_im,Complex.im_ofReal_mul,Complex.sub_im]
      ring
    have hY : 0 < w'.im := by
      rw [hIm]
      by_cases hEq : r = 1
      · simpa only [hEq,sub_self,zero_mul,one_mul,zero_add] using hw'
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hr.2 hEq)) hv)
          (mul_nonneg hr.1 hw'.le)
    have hC : |w'.re-E| ≤ Real.sqrt s := by
      rw [hRe]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1]
      exact (add_le_add (mul_le_mul_of_nonneg_left hVC (sub_nonneg.mpr hr.2))
        (mul_le_mul_of_nonneg_left hWC hr.1)).trans_eq (by ring)
    exact (hBounds w' hY hC).2
  have hBη : b+L ≤ z.im/2 := by rwa [hz]
  have hDiff := norm_interpolationReference_physicalStieltjes_sub_le hp₀ hp₁ h hPath d
    hL hLip hb hRanks hzP hBη hs.le (hSmall.trans (by norm_num))
    (freeStieltjes_isSubordination hn D (E := E) hs.le hη).1.le
    (by simpa only [hwE] using hFix) (by
      intro r hr
      change ‖∫ x, (spectralCauchyKernel (v+(r : ℂ)*((z+(s : ℂ)*m)-v)) x)^2 ∂μ‖ ≤ A
      rw [← hwE]
      exact hLine r hr) (by
      change (spectralMeasureStieltjes μ (z+(s : ℂ)*m)).im ≤ U
      rw [← hwE]
      exact hW.1)
  change ‖m-u‖ ≤ 4*(b+L)*U/z.im at hDiff
  rw [hz] at hDiff
  have hImDiff := (Complex.abs_im_le_norm (m-u)).trans (hDiff.trans hError)
  rw [Complex.sub_im,abs_le] at hImDiff
  have hLow : c/2 ≤ m.im := by linarith only [hLower,hImDiff.1,hc]
  have hUp : m.im ≤ U+c/2 := by
    have hU : u.im ≤ U := by rw [← hWu.2]; exact hV.1
    linarith only [hU,hImDiff.2,hc]
  refine ⟨hDiff,hLow,hUp,hDom.2,?_⟩
  let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
  let F := (n : ℂ)⁻¹*(∑ i, (inversePole d w i)^2)
  have hHeight : w.im = η+s*m.im := by simp only [w,m,subordinatePoint_im]
  have hHeightη : η ≤ w.im := by rw [hHeight]; exact le_add_of_nonneg_right (mul_nonneg hs.le (by linarith only [hLow,hc]))
  have hHt : s*(c/2) ≤ w.im := by
    rw [hHeight]
    linarith only [hη,mul_le_mul_of_nonneg_left hLow hs.le]
  have hBW : b+L ≤ w.im/2 := hbη.trans (div_le_div_of_nonneg_right hHeightη (by norm_num))
  have hD := norm_interpolationReference_squaredPoleAverage_sub_le hp₀ hp₁ h hPath d
    hL hLip hb hRanks hw' hBW
  have hU₀ : 0 ≤ U := (spectralMeasureStieltjes_im_pos μ hw').le.trans hW.1
  have hDelta : ‖F-K‖ ≤ (4*(b+L)*U)/(w.im^2) :=
    (hD.trans (mul_le_mul_of_nonneg_left hW.1 (by positivity))).trans_eq (by ring)
  have hFactor : s/w.im ≤ 2/c := by
    rw [div_le_div_iff₀ hw' hc]
    linarith only [hHt]
  have hFrac : 4*(b+L)*U/w.im ≤ c/8 :=
    (div_le_div_of_nonneg_left (by positivity) hη hHeightη).trans hError
  have hErr : s*‖F-K‖ ≤ 1/4 := by
    calc
      _ ≤ s*(4*(b+L)*U/w.im^2) := mul_le_mul_of_nonneg_left hDelta hs.le
      _ = (s/w.im)*(4*(b+L)*U/w.im) := by ring
      _ ≤ (2/c)*(c/8) := mul_le_mul hFactor hFrac (by positivity) (by positivity)
      _ = _ := by field_simp [hc.ne']; norm_num
  have hNK : s*‖K‖ ≤ 1/4 := (mul_le_mul_of_nonneg_left hW.2 hs.le).trans hSmall
  have hFinite : s*‖F‖ ≤ 1/2 := by
    have he : F = (F-K)+K := by ring
    have hTriangle : ‖F‖ ≤ ‖F-K‖+‖K‖ := calc
      _ = ‖(F-K)+K‖ := congrArg norm he
      _ ≤ _ := norm_add_le _ _
    have hh := mul_le_mul_of_nonneg_left hTriangle hs.le
    linarith only [hh,hErr,hNK]
  have he : characteristicSlope d s w = 1-(s : ℂ)*F := by
    rw [characteristicSlope,Fintype.card_fin,Complex.ofReal_div,Complex.ofReal_natCast]
    unfold F
    ring
  rw [he,Complex.sub_re,Complex.one_re,Complex.re_ofReal_mul]
  have hReal := mul_le_mul_of_nonneg_left ((le_abs_self F.re).trans (Complex.abs_re_le_norm F)) hs.le
  linarith only [hReal,hFinite]

end LevyProbe
