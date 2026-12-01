module

public import Gaussian.DeformedShiftVarianceContourAreaCombine

/-! The middle-height contour keeps its top and bottom edges. The two
spatial sides vanish when the derivative test is on its plateau. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem integral_helfferDbarTwice_mul_holomorphic_eq_both_horizontals
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 1 χ)
    {a b r h : ℝ} (hab : a ≤ b) (hrh : r ≤ h) (hN : ∀ y ∈ Icc r h, y ≠ 0)
    (hfa : f a=0) (hfa' : deriv f a=0) (hfb : f b=0) (hfb' : deriv f b=0)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0}) :
    let z (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    let T (y : ℝ) := ∫ x in Icc a b, helfferAlmostAnalytic f χ x y*F (z x y)
    (∫ p in Icc a b ×ˢ Icc r h, helfferDbarTwice f χ p.1 p.2*F (z p.1 p.2)) =
      Complex.I*(T h-T r) := by
  intro z T
  have hGreen := integral_helfferDbarTwice_mul_holomorphic_eq_rectangle_boundary hf hχ hab hrh hN hF
  dsimp only at hGreen
  have hA (y : ℝ) : helfferAlmostAnalytic f χ a y=0 := by simp [helfferAlmostAnalytic,hfa,hfa']
  have hB (y : ℝ) : helfferAlmostAnalytic f χ b y=0 := by simp [helfferAlmostAnalytic,hfb,hfb']
  simp only [hA,hB,zero_mul,sub_self,integral_zero,zero_add] at hGreen
  have hW (y : ℝ) (hy : y ≠ 0) :
      IntegrableOn (fun x => helfferAlmostAnalytic f χ x y*F (z x y)) (Icc a b) := by
    let S := {v : ℂ | v.im ≠ 0}
    have hC : Continuous (fun x => z x y) := by unfold z; fun_prop
    have hG : Continuous (fun x => helfferAlmostAnalytic f χ x y) :=
      (continuous_uncurry_helfferAlmostAnalytic hf hχ.continuous).comp (continuous_id.prodMk continuous_const)
    have hZ : MapsTo (fun x => z x y) (Icc a b) S := fun x _ => by
      simpa [z,S,Complex.mul_im] using hy
    exact (hG.continuousOn.mul (hF.continuousOn.comp hC.continuousOn hZ)).integrableOn_compact isCompact_Icc
  rw [integral_sub (hW h (hN h (right_mem_Icc.mpr hrh))) (hW r (hN r (left_mem_Icc.mpr hrh)))] at hGreen
  exact hGreen

/-- A horizontal bilinear trace at two fixed, possibly opposite heights. -/
def deformedShiftVarianceContourHorizontalPair (f g χ : ℝ → ℝ) (a b y v : ℝ)
    (K : ℂ → ℂ → ℂ) : ℂ :=
  ∫ x in Icc a b, ∫ w in Icc a b, helfferAlmostAnalytic f χ x y*helfferAlmostAnalytic g χ w v*
    K ((x:ℂ)+(y:ℂ)*Complex.I) ((w:ℂ)+(v:ℂ)*Complex.I)

theorem deformedShiftVarianceContourAreaPair_eq_both_horizontals
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {a b r h r' h' : ℝ} (hab : a ≤ b) (hrh : r ≤ h) (hrh' : r' ≤ h')
    (hN : ∀ y ∈ Icc r h, y ≠ 0) (hN' : ∀ y ∈ Icc r' h', y ≠ 0)
    (hfa : f a=0) (hfa' : deriv f a=0) (hfb : f b=0) (hfb' : deriv f b=0)
    (hga : g a=0) (hga' : deriv g a=0) (hgb : g b=0) (hgb' : deriv g b=0)
    {K : ℂ → ℂ → ℂ}
    (hK : let S := {z : ℂ | z.im ≠ 0}; DifferentiableOn ℂ (uncurry K) (S ×ˢ S)) :
    let D := Icc a b ×ˢ Icc r h
    let D' := Icc a b ×ˢ Icc r' h'
    let H (y v : ℝ) := deformedShiftVarianceContourHorizontalPair f g χ a b y v K
    deformedShiftVarianceContourAreaPair f g χ D D' K =
      -(H h h'-H r h'-H h r'+H r r') := by
  intro D D' H
  let S := {z : ℂ | z.im ≠ 0}
  let z (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
  let A (p : ℝ × ℝ) := helfferDbarTwice f χ p.1 p.2
  let T (v x : ℝ) := helfferAlmostAnalytic g χ x v
  let L (v : ℝ) (p : ℝ × ℝ) (x : ℝ) := A p*T v x*K (z p.1 p.2) (z x v)
  have hD : MeasurableSet D := measurableSet_Icc.prod measurableSet_Icc
  have hChart : Continuous (uncurry z) := by unfold uncurry z; fun_prop
  have hz (x y : ℝ) (hy : y ≠ 0) : z x y ∈ S := by simpa [z,S,Complex.mul_im] using hy
  have hKs (p : ℝ × ℝ) (hp : p ∈ D) : DifferentiableOn ℂ (K (z p.1 p.2)) S :=
    hK.comp ((differentiableOn_const (c:=z p.1 p.2) (s:=S)).prodMk differentiableOn_id)
      (fun _ h => ⟨hz p.1 p.2 (hN p.2 hp.2),h⟩)
  have hKf (x v : ℝ) (hv : v ≠ 0) : DifferentiableOn ℂ (fun w => K w (z x v)) S :=
    hK.comp (differentiableOn_id.prodMk (differentiableOn_const (c:=z x v) (s:=S)))
      (fun _ h => ⟨h,hz x v hv⟩)
  have hL (v : ℝ) (hv : v ≠ 0) :
      Integrable (uncurry (L v)) ((volume.restrict D).prod (volume.restrict (Icc a b))) := by
    have hTC : Continuous (T v) :=
      (continuous_uncurry_helfferAlmostAnalytic hg hχ.continuous).comp (continuous_id.prodMk continuous_const)
    have hA : Continuous A := continuous_uncurry_helfferDbarTwice hf hχ
    have hZ : Continuous (fun p : (ℝ × ℝ) × ℝ => (z p.1.1 p.1.2,z p.2 v)) :=
      (hChart.comp continuous_fst).prodMk (hChart.comp (continuous_snd.prodMk continuous_const))
    have hK' : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => K (z p.1.1 p.1.2) (z p.2 v)) (D ×ˢ Icc a b) :=
      hK.continuousOn.comp hZ.continuousOn (fun p hp => ⟨hz p.1.1 p.1.2 (hN p.1.2 hp.1.2),hz p.2 v hv⟩)
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact ((((hA.comp continuous_fst).mul (hTC.comp continuous_snd)).continuousOn).mul hK').integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  have hPairInt (y v : ℝ) (hy : y ≠ 0) (hv : v ≠ 0) :
      Integrable (fun p : ℝ × ℝ => helfferAlmostAnalytic f χ p.1 y*T v p.2*K (z p.1 y) (z p.2 v))
        ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    have hfC : Continuous (fun x => helfferAlmostAnalytic f χ x y) :=
      (continuous_uncurry_helfferAlmostAnalytic hf hχ.continuous).comp (continuous_id.prodMk continuous_const)
    have hgC : Continuous (T v) :=
      (continuous_uncurry_helfferAlmostAnalytic hg hχ.continuous).comp (continuous_id.prodMk continuous_const)
    have hZ : Continuous (fun p : ℝ × ℝ => (z p.1 y,z p.2 v)) :=
      (hChart.comp (continuous_fst.prodMk continuous_const)).prodMk
        (hChart.comp (continuous_snd.prodMk continuous_const))
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (((hfC.comp continuous_fst).mul (hgC.comp continuous_snd)).continuousOn.mul
      (hK.continuousOn.comp hZ.continuousOn (fun p _ => ⟨hz p.1 y hy,hz p.2 v hv⟩))).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hr := hN r (left_mem_Icc.mpr hrh)
  have hh := hN h (right_mem_Icc.mpr hrh)
  have hr' := hN' r' (left_mem_Icc.mpr hrh')
  have hh' := hN' h' (right_mem_Icc.mpr hrh')
  have hOne (v : ℝ) (hv : v ≠ 0) :
      (∫ p in D, ∫ x in Icc a b, L v p x) = Complex.I*(H h v-H r v) := by
    rw [integral_integral_swap (hL v hv)]
    have hInner (x : ℝ) :
        (∫ p in D, L v p x) = Complex.I*((∫ y in Icc a b, helfferAlmostAnalytic f χ y h*T v x*
            K (z y h) (z x v))-
          ∫ y in Icc a b, helfferAlmostAnalytic f χ y r*T v x*K (z y r) (z x v)) := by
      have h := integral_helfferDbarTwice_mul_holomorphic_eq_both_horizontals hf hχ hab hrh hN
        hfa hfa' hfb hfb' (hKf x v hv)
      dsimp only at h
      simp only [L,A,mul_right_comm _ (T v x),integral_mul_const]
      change (∫ p in D, helfferDbarTwice f χ p.1 p.2*K (z p.1 p.2) (z x v))*T v x = _
      rw [h]
      ring
    simp_rw [hInner,integral_const_mul]
    rw [integral_sub (MeasureTheory.Integrable.integral_prod_right (hPairInt h v hh hv))
      (MeasureTheory.Integrable.integral_prod_right (hPairInt r v hr hv))]
    have hSwap (y : ℝ) (hy : y ≠ 0) : H y v =
        ∫ x in Icc a b, ∫ w in Icc a b,
          helfferAlmostAnalytic f χ w y*T v x*K (z w y) (z x v) :=
      integral_integral_swap (f := fun w x =>
        helfferAlmostAnalytic f χ w y*T v x*K (z w y) (z x v)) (hPairInt y v hy hv)
    rw [hSwap h hh,hSwap r hr]
  have hTwo (p : ℝ × ℝ) (hp : p ∈ D) :
      (∫ x in D', A p*helfferDbarTwice g χ x.1 x.2*K (z p.1 p.2) (z x.1 x.2)) =
        Complex.I*((∫ x in Icc a b, L h' p x)-(∫ x in Icc a b, L r' p x)) := by
    have h := integral_helfferDbarTwice_mul_holomorphic_eq_both_horizontals hg hχ hab hrh' hN'
      hga hga' hgb hgb' (hKs p hp)
    dsimp only at h
    simp only [L,T,mul_assoc,integral_const_mul]
    change A p*(∫ x in D', helfferDbarTwice g χ x.1 x.2*K (z p.1 p.2) (z x.1 x.2)) = _
    rw [h]
    ring
  unfold deformedShiftVarianceContourAreaPair
  change (∫ p in D, ∫ x in D', A p*helfferDbarTwice g χ x.1 x.2*K (z p.1 p.2) (z x.1 x.2)) = _
  calc
    _ = ∫ p in D, Complex.I*((∫ x in Icc a b, L h' p x)-(∫ x in Icc a b, L r' p x)) :=
      setIntegral_congr_fun hD hTwo
    _ = _ := by
      have hHI : IntegrableOn (fun p => ∫ x in Icc a b, L h' p x) D :=
        MeasureTheory.Integrable.integral_prod_left (hL h' hh')
      have hRI : IntegrableOn (fun p => ∫ x in Icc a b, L r' p x) D :=
        MeasureTheory.Integrable.integral_prod_left (hL r' hr')
      rw [integral_const_mul,integral_sub hHI hRI,hOne h' hh',hOne r' hr']
      calc
        _ = (Complex.I*Complex.I)*(H h h'-H r h'-H h r'+H r r') := by ring
        _ = _ := by rw [Complex.I_mul_I,neg_one_mul]

end LevyProbe
