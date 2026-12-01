module

public import Gaussian.DeformedShiftVarianceContourAreaLinear

/-! Exact separation of endpoint terms and the two variance primitives on
finite rectangles. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem deformedShiftVarianceContourAreaPair_eq_nested
    (f g χ : ℝ → ℝ) (D D' : Set (ℝ × ℝ)) (K : ℂ → ℂ → ℂ) :
    let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    deformedShiftVarianceContourAreaPair f g χ D D' K =
      ∫ p in D, helfferDbarTwice f χ p.1 p.2*(∫ q in D',
        helfferDbarTwice g χ q.1 q.2*K (z p) (z q)) := by
  intro z
  unfold deformedShiftVarianceContourAreaPair
  simp_rw [mul_assoc,integral_const_mul]
  rfl

private theorem chart_continuous_deformedShiftVarianceContour :
    Continuous (fun p : ℝ × ℝ => (p.1:ℂ)+(p.2:ℂ)*Complex.I) := by fun_prop

private theorem chart_im_ne_zero_deformedShiftVarianceContour
    {a b r h : ℝ} (hN : ∀ y ∈ Icc r h, y ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ Icc a b ×ˢ Icc r h) :
    ((p.1:ℂ)+(p.2:ℂ)*Complex.I).im ≠ 0 := by
  simpa [Complex.mul_im] using hN p.2 hp.2

theorem deformedShiftVarianceContourAreaPair_add_scaled
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {a b r h r' h' : ℝ}
    (hN : ∀ y ∈ Icc r h, y ≠ 0) (hN' : ∀ y ∈ Icc r' h', y ≠ 0)
    {K L : ℂ → ℂ → ℂ}
    (hK : let S := {z : ℂ | z.im ≠ 0}; ContinuousOn (uncurry K) (S ×ˢ S))
    (hL : let S := {z : ℂ | z.im ≠ 0}; ContinuousOn (uncurry L) (S ×ˢ S)) (v : ℂ) :
    let D := Icc a b ×ˢ Icc r h
    let D' := Icc a b ×ˢ Icc r' h'
    deformedShiftVarianceContourAreaPair f g χ D D' (fun z w => K z w+v*L z w) =
      deformedShiftVarianceContourAreaPair f g χ D D' K+
        v*deformedShiftVarianceContourAreaPair f g χ D D' L := by
  intro D D'
  let S := {z : ℂ | z.im ≠ 0}
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let Z (p : (ℝ × ℝ) × (ℝ × ℝ)) := (z p.1,z p.2)
  let A := uncurry (helfferDbarTwice f χ)
  let B := uncurry (helfferDbarTwice g χ)
  let T (M : ℂ → ℂ → ℂ) (p : ℝ × ℝ) := A p*(∫ q in D', B q*M (z p) (z q))
  have hz : Continuous z := chart_continuous_deformedShiftVarianceContour
  have hZ : Continuous Z := (hz.comp continuous_fst).prodMk (hz.comp continuous_snd)
  have hMap : MapsTo Z (D ×ˢ D') (S ×ˢ S) := fun p hp =>
    ⟨chart_im_ne_zero_deformedShiftVarianceContour hN hp.1,
      chart_im_ne_zero_deformedShiftVarianceContour hN' hp.2⟩
  have hKC : ContinuousOn (uncurry K ∘ Z) (D ×ˢ D') := hK.comp hZ.continuousOn hMap
  have hLC : ContinuousOn (uncurry L ∘ Z) (D ×ˢ D') := hL.comp hZ.continuousOn hMap
  have hB : Continuous B := continuous_uncurry_helfferDbarTwice hg hχ
  have hTm {M : ℂ → ℂ → ℂ} (hM : ContinuousOn (uncurry M ∘ Z) (D ×ˢ D')) :
      IntegrableOn (T M) D :=
    integrableOn_deformedShiftVarianceContourAreaPair_integrand hf hg hχ
      (isCompact_Icc.prod isCompact_Icc) (isCompact_Icc.prod isCompact_Icc) hM
  have hTi {M : ℂ → ℂ → ℂ} (hM : ContinuousOn (uncurry M ∘ Z) (D ×ˢ D'))
      (p : ℝ × ℝ) (hp : p ∈ D) :
      IntegrableOn (fun q => B q*M (z p) (z q)) D' := by
    have hS : ContinuousOn (fun q => M (z p) (z q)) D' :=
      hM.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hp,hq⟩)
    exact (hB.continuousOn.mul hS).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp_rw [deformedShiftVarianceContourAreaPair_eq_nested]
  change (∫ p in D, T (fun z w => K z w+v*L z w) p) =
    (∫ p in D, T K p)+v*(∫ p in D, T L p)
  rw [← integral_const_mul,← integral_add (hTm hKC) ((hTm hLC).const_mul v)]
  apply setIntegral_congr_fun (show MeasurableSet D from measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  unfold T
  have hPoint (q : ℝ × ℝ) :
      B q*(K (z p) (z q)+v*L (z p) (z q)) =
        B q*K (z p) (z q)+v*(B q*L (z p) (z q)) := by ring
  simp_rw [hPoint]
  rw [integral_add (hTi hKC p hp) ((hTi hLC p hp).const_mul v),integral_const_mul]
  ring

theorem integral_deformedShiftVarianceContourAreaEndpoint_sub_sub_eq
    {f g j χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hj : ContDiff ℝ 2 j)
    (hχ : ContDiff ℝ 1 χ) {a b r h r' h' : ℝ}
    (hN : ∀ y ∈ Icc r h, y ≠ 0) (hN' : ∀ y ∈ Icc r' h', y ≠ 0)
    {K L : ℂ → ℂ → ℂ}
    (hK : let S := {z : ℂ | z.im ≠ 0}; ContinuousOn (uncurry K) (S ×ˢ S))
    (hL : let S := {z : ℂ | z.im ≠ 0}; ContinuousOn (uncurry L) (S ×ˢ S)) :
    let D := Icc a b ×ˢ Icc r h
    let D' := Icc a b ×ˢ Icc r' h'
    let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
    let E (e y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
    let U (e : ℝ) (p : ℝ × ℝ) (y : ℝ) := helfferDbarTwice g χ e y*K (z p) (E e y)
    (∫ p in D, helfferDbarTwice f χ p.1 p.2*
      ((∫ y in Icc r' h', U b p y-U a p y)-
        ∫ q in D', helfferDbarTwice j χ q.1 q.2*L (z p) (z q))) =
      deformedShiftVarianceContourAreaEndpoint f g χ D b r' h' K-
        deformedShiftVarianceContourAreaEndpoint f g χ D a r' h' K-
          deformedShiftVarianceContourAreaPair f j χ D D' L := by
  intro D D' z E U
  let S := {z : ℂ | z.im ≠ 0}
  let A := uncurry (helfferDbarTwice f χ)
  let B := uncurry (helfferDbarTwice j χ)
  let W₁ (p : ℝ × ℝ) := A p*(∫ y in Icc r' h', U b p y)
  let W₀ (p : ℝ × ℝ) := A p*(∫ y in Icc r' h', U a p y)
  let J (p : ℝ × ℝ) := A p*(∫ q in D', B q*L (z p) (z q))
  have hz : Continuous z := chart_continuous_deformedShiftVarianceContour
  have hEn (e : ℝ) : Continuous (E e) := by unfold E; fun_prop
  have hK' (e : ℝ) : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => K (z p.1) (E e p.2))
      (D ×ˢ Icc r' h') := by
    let Z (p : (ℝ × ℝ) × ℝ) := (z p.1,E e p.2)
    have hZ : Continuous Z := (hz.comp continuous_fst).prodMk ((hEn e).comp continuous_snd)
    have hMap : MapsTo Z (D ×ˢ Icc r' h') (S ×ˢ S) := by
      intro p hp
      refine ⟨chart_im_ne_zero_deformedShiftVarianceContour hN hp.1,?_⟩
      simpa [Z,E,S,Complex.mul_im] using hN' p.2 hp.2
    change ContinuousOn (uncurry K ∘ Z) (D ×ˢ Icc r' h')
    exact hK.comp hZ.continuousOn hMap
  have hL' : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => L (z p.1) (z p.2)) (D ×ˢ D') := by
    let Z (p : (ℝ × ℝ) × (ℝ × ℝ)) := (z p.1,z p.2)
    have hZ : Continuous Z := (hz.comp continuous_fst).prodMk (hz.comp continuous_snd)
    have hMap : MapsTo Z (D ×ˢ D') (S ×ˢ S) := fun p hp =>
      ⟨chart_im_ne_zero_deformedShiftVarianceContour hN hp.1,
        chart_im_ne_zero_deformedShiftVarianceContour hN' hp.2⟩
    change ContinuousOn (uncurry L ∘ Z) (D ×ˢ D')
    exact hL.comp hZ.continuousOn hMap
  have hW (e : ℝ) : IntegrableOn (fun p => A p*(∫ y in Icc r' h', U e p y)) D :=
    integrableOn_deformedShiftVarianceContourAreaEndpoint_integrand hf hg hχ
      (isCompact_Icc.prod isCompact_Icc) (hK' e)
  have hW₁ : IntegrableOn W₁ D := hW b
  have hW₀ : IntegrableOn W₀ D := hW a
  have hJ : IntegrableOn J D :=
    integrableOn_deformedShiftVarianceContourAreaPair_integrand hf hj hχ
      (isCompact_Icc.prod isCompact_Icc) (isCompact_Icc.prod isCompact_Icc) hL'
  rw [deformedShiftVarianceContourAreaPair_eq_nested]
  change _ = (∫ p in D, W₁ p)-(∫ p in D, W₀ p)-(∫ p in D, J p)
  have hWD : IntegrableOn (fun p => W₁ p-W₀ p) D := hW₁.sub hW₀
  rw [← integral_sub hW₁ hW₀,← integral_sub hWD hJ]
  apply setIntegral_congr_fun (show MeasurableSet D from measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  have hU (e : ℝ) : IntegrableOn (U e p) (Icc r' h') := by
    have hK₀ : ContinuousOn (fun y => K (z p) (E e y)) (Icc r' h') :=
      (hK' e).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hp,hy⟩)
    have hB₀ : Continuous (fun y => helfferDbarTwice g χ e y) :=
      (continuous_uncurry_helfferDbarTwice hg hχ).comp (continuous_const.prodMk continuous_id)
    exact (hB₀.continuousOn.mul hK₀).integrableOn_compact isCompact_Icc
  change A p*((∫ y in Icc r' h', U b p y-U a p y)-(∫ q in D', B q*L (z p) (z q))) =
    W₁ p-W₀ p-J p
  rw [integral_sub (hU b) (hU a)]
  unfold W₁ W₀ J
  ring

end LevyProbe
