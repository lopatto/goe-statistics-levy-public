module

public import Gaussian.DeformedShiftVarianceContourMixedWeights

/-! The exact cancellation of the two imaginary trace corrections makes
the replacement by real weights cost one microscopic height. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

/-- The two mixed simple poles with the original almost-analytic tests. -/
def deformedShiftVarianceContourMixedWeighted (f g χ : ℝ → ℝ) (a b ε : ℝ) : ℂ :=
  (∫ y in Icc a b, ∫ x in Icc a b, helfferAlmostAnalytic f χ x ε *
    helfferAlmostAnalytic g χ y (-ε) * (((x-y:ℝ):ℂ)+((2*ε:ℝ):ℂ)*Complex.I)⁻¹) +
  (∫ y in Icc a b, ∫ x in Icc a b, helfferAlmostAnalytic f χ x (-ε) *
    helfferAlmostAnalytic g χ y ε * (((x-y:ℝ):ℂ)-((2*ε:ℝ):ℂ)*Complex.I)⁻¹)

private theorem continuous_deformedShiftVarianceContourPoissonKernel {ε : ℝ} (hε : 0 < ε) :
    Continuous (deformedShiftVarianceContourPoissonKernel ε) := by
  unfold deformedShiftVarianceContourPoissonKernel
  exact continuous_const.div ((continuous_id.pow 2).add continuous_const) (fun _ => by positivity)

private theorem integral_norm_deformedShiftVarianceContourPoissonKernel_translate_le
    {ε a b : ℝ} (hε : 0 < ε) (hab : a ≤ b) (y : ℝ) :
    (∫ x in Icc a b, deformedShiftVarianceContourPoissonKernel ε (x-y)) ≤ Real.pi*ε := by
  have hEq (x : ℝ) :
      deformedShiftVarianceContourPoissonKernel ε (x-y) = ε^2/((y-x)^2+ε^2) := by
    unfold deformedShiftVarianceContourPoissonKernel
    rw [show (x-y)^2=(y-x)^2 by ring]
  simp_rw [hEq]
  exact integral_Icc_deformedShiftVarianceContourPoisson_le hε y hab

theorem abs_deformedShiftVarianceContourMixedWeighted_re_sub_le
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {a b ε M₀ M₁ : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hχ : χ ε = 1) (hχ' : χ (-ε) = 1)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hF : ∀ x ∈ Icc a b, |f x| ≤ M₀) (hF' : ∀ x ∈ Icc a b, |deriv f x| ≤ M₁) :
    let L₀ := ∫ y in Icc a b, |g y|
    let L₁ := ∫ y in Icc a b, |deriv g y|
    let L₂ := ∫ x in Icc a b, |deriv f x|
    |(deformedShiftVarianceContourMixedWeighted f g χ a b ε).re -
      (deformedShiftVarianceContourMixedPhysical f g a b ε).re| ≤
      ε*L₂*L₁+(2*Real.pi*ε)*(M₁*L₀+M₀*L₁) := by
  intro L₀ L₁ L₂
  let S := Icc a b
  let μ := (volume : Measure ℝ).restrict S
  let H := deformedShiftVarianceContourHilbertKernel (2*ε)
  let Q := deformedShiftVarianceContourPoissonKernel (2*ε)
  let E (p : ℝ × ℝ) :=
    2*ε^2*deriv f p.1*deriv g p.2*H (p.1-p.2) +
      (deriv f p.1*g p.2-f p.1*deriv g p.2)*Q (p.1-p.2)
  have hδ : 0 < 2*ε := by positivity
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hfd := hf.continuous_deriv_one
  have hgd := hg.continuous_deriv_one
  have hHC : Continuous H := continuous_deformedShiftVarianceContourHilbertKernel hδ
  have hQC : Continuous Q := continuous_deformedShiftVarianceContourPoissonKernel hδ
  have hE : Continuous E := by unfold E; fun_prop
  have hEI : Integrable E (μ.prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hE.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hEY : Integrable (fun y => ∫ x, E (x,y) ∂μ) μ :=
    MeasureTheory.Integrable.integral_prod_right hEI
  have hB (y : ℝ) :
      ‖∫ x, E (x,y) ∂μ‖ ≤ ε*L₂*|deriv g y|+(2*Real.pi*ε)*(M₁*|g y|+M₀*|deriv g y|) := by
    have hP (x : ℝ) (hx : x ∈ S) :
        |E (x,y)| ≤ ε*|deriv g y| * |deriv f x|+
          (M₁*|g y|+M₀*|deriv g y|)*Q (x-y) := by
      unfold E
      apply (abs_add_le _ _).trans
      apply add_le_add
      · have h := abs_deformedShiftVarianceContourHilbertKernel_le_inv_height hδ (x-y)
        have hA : 0 ≤ 2*ε^2*|deriv f x| *|deriv g y| := by positivity
        simp only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),abs_pow,abs_of_pos hε]
        calc
          _ ≤ (2*ε^2*|deriv f x| * |deriv g y|)*(2*ε)⁻¹ := mul_le_mul_of_nonneg_left h hA
          _ = _ := by
            field_simp [hε.ne']
      · have hQ := deformedShiftVarianceContourPoissonKernel_nonneg (2*ε) (x-y)
        rw [abs_mul,abs_of_nonneg hQ]
        apply mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) hQ
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hF' x hx) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hF x hx) (abs_nonneg _))
    have hX : Integrable (fun x => E (x,y)) μ :=
      (hE.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact isCompact_Icc
    have hDX : Integrable (fun x => |deriv f x|) μ :=
      hfd.abs.continuousOn.integrableOn_compact isCompact_Icc
    have hQX : Integrable (fun x => Q (x-y)) μ :=
      (hQC.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact isCompact_Icc
    calc
      _ ≤ ∫ x, |E (x,y)| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) (fun x => E (x,y))
      _ ≤ ∫ x, ε*|deriv g y| * |deriv f x|+(M₁*|g y|+M₀*|deriv g y|)*Q (x-y) ∂μ :=
        setIntegral_mono_on hX.abs ((hDX.const_mul _).add (hQX.const_mul _)) measurableSet_Icc hP
      _ ≤ _ := by
        rw [integral_add (hDX.const_mul _) (hQX.const_mul _),integral_const_mul,integral_const_mul]
        have hQI := mul_le_mul_of_nonneg_left
          (integral_norm_deformedShiftVarianceContourPoissonKernel_translate_le hδ hab y)
          (by positivity : 0 ≤ M₁*|g y|+M₀*|deriv g y|)
        change _ * L₂ + _ ≤ _
        linarith only [hQI,
          show ε*|deriv g y| * L₂ = ε*L₂*|deriv g y| by ring,
          show (M₁*|g y|+M₀*|deriv g y|)*(Real.pi*(2*ε)) =
            (2*Real.pi*ε)*(M₁*|g y|+M₀*|deriv g y|) by ring]
  have hMain : ‖∫ y, (∫ x, E (x,y) ∂μ) ∂μ‖ ≤
      ε*L₂*L₁+(2*Real.pi*ε)*(M₁*L₀+M₀*L₁) := by
    have hG₀ : Integrable (fun y => |g y|) μ := hgc.abs.continuousOn.integrableOn_compact isCompact_Icc
    have hG₁ : Integrable (fun y => |deriv g y|) μ := hgd.abs.continuousOn.integrableOn_compact isCompact_Icc
    let U (y : ℝ) := (ε*L₂)*|deriv g y|
    let V (y : ℝ) := M₁*|g y|+M₀*|deriv g y|
    have hU : Integrable U μ := hG₁.const_mul _
    have hV : Integrable V μ := (hG₀.const_mul _).add (hG₁.const_mul _)
    have hW : Integrable (fun y => (2*Real.pi*ε)*V y) μ := hV.const_mul _
    calc
      _ ≤ ∫ y, ‖∫ x, E (x,y) ∂μ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, U y+(2*Real.pi*ε)*V y ∂μ := integral_mono hEY.norm (hU.add hW) hB
      _ = _ := by
        rw [integral_add hU hW,integral_const_mul]
        unfold V
        rw [integral_const_mul,integral_add (hG₀.const_mul _) (hG₁.const_mul _),
          integral_const_mul,integral_const_mul]
  -- Pass back to the original complex integrals using finite-product Fubini.
  let D (δ : ℝ) (p : ℝ × ℝ) : ℂ := (((p.1-p.2:ℝ):ℂ)+(δ:ℂ)*Complex.I)⁻¹
  let U (v : ℝ → ℝ) (h : ℝ) (x : ℝ) := helfferAlmostAnalytic v χ x h
  let K₁ (p : ℝ × ℝ) := U f ε p.1*U g (-ε) p.2*D (2*ε) p
  let K₂ (p : ℝ × ℝ) := U f (-ε) p.1*U g ε p.2*D (-(2*ε)) p
  let J₁ (p : ℝ × ℝ) := (f p.1:ℂ)*(g p.2:ℂ)*D (2*ε) p
  let J₂ (p : ℝ × ℝ) := (f p.1:ℂ)*(g p.2:ℂ)*D (-(2*ε)) p
  have hD (δ : ℝ) (hδ₀ : δ ≠ 0) : Continuous (D δ) := by
    unfold D
    apply Continuous.inv₀ (by fun_prop)
    intro _ he
    exact hδ₀ (by simpa [Complex.mul_im] using congrArg Complex.im he)
  have hUf (h : ℝ) : Continuous (U f h) := by unfold U helfferAlmostAnalytic; fun_prop
  have hUg (h : ℝ) : Continuous (U g h) := by unfold U helfferAlmostAnalytic; fun_prop
  have hK₁ : Continuous K₁ := ((hUf _).comp continuous_fst |>.mul ((hUg _).comp continuous_snd)).mul (hD _ hδ.ne')
  have hK₂ : Continuous K₂ := ((hUf _).comp continuous_fst |>.mul ((hUg _).comp continuous_snd)).mul (hD _ (neg_ne_zero.mpr hδ.ne'))
  have hJ (δ : ℝ) (hδ₀ : δ ≠ 0) : Continuous (fun p : ℝ × ℝ =>
      (f p.1:ℂ)*(g p.2:ℂ)*D δ p) :=
    ((Complex.continuous_ofReal.comp (hfc.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (hgc.comp continuous_snd))).mul (hD δ hδ₀)
  have hJ₁ : Continuous J₁ := hJ _ hδ.ne'
  have hJ₂ : Continuous J₂ := hJ _ (neg_ne_zero.mpr hδ.ne')
  have hAllI (v : ℝ × ℝ → ℂ) (hv : Continuous v) : Integrable v (μ.prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hv.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hAll (v : ℝ × ℝ → ℂ) (hv : Continuous v) :
      (∫ y, ∫ x, v (x,y) ∂μ ∂μ).re = (∫ p, v p ∂μ.prod μ).re := by
    rw [integral_prod_symm v (hAllI v hv)]
  have hLeft :
      (deformedShiftVarianceContourMixedWeighted f g χ a b ε).re -
        (deformedShiftVarianceContourMixedPhysical f g a b ε).re =
        (∫ p, K₁ p+K₂ p-(J₁ p+J₂ p) ∂μ.prod μ).re := by
    unfold deformedShiftVarianceContourMixedWeighted deformedShiftVarianceContourMixedPhysical
    have hPole (x y : ℝ) : (((x-y:ℝ):ℂ)-((2*ε:ℝ):ℂ)*Complex.I)⁻¹ =
        D (-(2*ε)) (x,y) := by
      unfold D
      rw [Complex.ofReal_neg,neg_mul,sub_eq_add_neg]
    simp only [Complex.add_re,hPole,show -2*ε = -(2*ε) by ring]
    change (∫ y, ∫ x, K₁ (x,y) ∂μ ∂μ).re+(∫ y, ∫ x, K₂ (x,y) ∂μ ∂μ).re -
      ((∫ y, ∫ x, J₁ (x,y) ∂μ ∂μ).re+(∫ y, ∫ x, J₂ (x,y) ∂μ ∂μ).re) = _
    have hKSum : Integrable (fun p => K₁ p+K₂ p) (μ.prod μ) := (hAllI _ hK₁).add (hAllI _ hK₂)
    have hJSum : Integrable (fun p => J₁ p+J₂ p) (μ.prod μ) := (hAllI _ hJ₁).add (hAllI _ hJ₂)
    rw [hAll K₁ hK₁,hAll K₂ hK₂,hAll J₁ hJ₁,hAll J₂ hJ₂,
      integral_sub hKSum hJSum,
      integral_add (hAllI _ hK₁) (hAllI _ hK₂),integral_add (hAllI _ hJ₁) (hAllI _ hJ₂)]
    simp only [Complex.add_re,Complex.sub_re]
  have hA := (hAllI _ hK₁).add (hAllI _ hK₂) |>.sub ((hAllI _ hJ₁).add (hAllI _ hJ₂))
  have hRe : (∫ p, (K₁ p+K₂ p-(J₁ p+J₂ p)).re ∂μ.prod μ) =
      (∫ p, K₁ p+K₂ p-(J₁ p+J₂ p) ∂μ.prod μ).re := integral_re hA
  rw [hLeft,← hRe]
  have hPoint (p : ℝ × ℝ) : (K₁ p+K₂ p-(J₁ p+J₂ p)).re=E p := by
    have hW := re_deformedShiftVarianceContour_mixedWeights (f:=f) (g:=g) (x:=p.1) (y:=p.2) hε hχ hχ'
    have hK : (K₁ p+K₂ p).re =
        2*f p.1*g p.2*H (p.1-p.2)+E p := by
      dsimp only at hW
      dsimp only [K₁,K₂,U,D,E,H,Q]
      rw [hW]
      ring
    have hJ : (J₁ p+J₂ p).re = 2*f p.1*g p.2*H (p.1-p.2) := by
      have hEven : deformedShiftVarianceContourHilbertKernel (-(2*ε)) (p.1-p.2) =
          H (p.1-p.2) := by unfold H deformedShiftVarianceContourHilbertKernel; rw [neg_sq]
      simp only [J₁,J₂,D,Complex.add_re,← Complex.ofReal_mul,Complex.re_ofReal_mul,
        re_inv_deformedShiftVarianceContour_physicalPole,hEven]
      change _ * H _ + _ * H _ = _
      ring
    rw [Complex.sub_re,hK,hJ]
    ring
  have hValues :
      (∫ p, (K₁ p+K₂ p-(J₁ p+J₂ p)).re ∂μ.prod μ) = ∫ p, E p ∂μ.prod μ :=
    integral_congr_ae (ae_of_all _ hPoint)
  rw [hValues,integral_prod_symm E hEI,← Real.norm_eq_abs]
  exact hMain

end LevyProbe
