module

public import Gaussian.DeformedShiftVarianceContourLogAnalytic
public import Gaussian.DeformedShiftVarianceContourAreaCombine

/-! Horizontal integration by parts in both variables replaces the
actual covariance kernel by its joint logarithmic primitive. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

theorem deformedShiftVarianceContourAreaPair_swap
    {f g χ : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hχ : ContDiff ℝ 1 χ)
    {D D' : Set (ℝ × ℝ)} (hD : IsCompact D) (hD' : IsCompact D')
    {K : ℂ → ℂ → ℂ}
    (hK : let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
      ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K (z p.1) (z p.2)) (D ×ˢ D')) :
    deformedShiftVarianceContourAreaPair f g χ D D' K =
      deformedShiftVarianceContourAreaPair g f χ D' D (fun z w => K w z) := by
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let A := uncurry (helfferDbarTwice f χ)
  let B := uncurry (helfferDbarTwice g χ)
  let W (p q : ℝ × ℝ) := A p*B q*K (z p) (z q)
  have hC : ContinuousOn (uncurry W) (D ×ˢ D') :=
    (((continuous_uncurry_helfferDbarTwice hf hχ).comp continuous_fst).mul
      ((continuous_uncurry_helfferDbarTwice hg hχ).comp continuous_snd)).continuousOn.mul hK
  have hI : Integrable (uncurry W) ((volume.restrict D).prod (volume.restrict D')) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hC.integrableOn_compact (hD.prod hD')
  change (∫ p in D, ∫ q in D', W p q) = _
  rw [integral_integral_swap hI]
  unfold deformedShiftVarianceContourAreaPair W A B uncurry
  simp_rw [mul_comm (helfferDbarTwice f χ _ _) (helfferDbarTwice g χ _ _)]
  rfl

theorem deformedShiftVarianceContourAreaPair_deriv_second_eq_neg_of_endpoints
    {f g χ : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hχ : ContDiff ℝ 1 χ)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    {a b r h : ℝ} (hab : a ≤ b) (hN : ∀ y ∈ Icc r h, y ≠ 0)
    (ha : ∀ y ∈ Icc r h, helfferDbarTwice g χ a y=0)
    (hb : ∀ y ∈ Icc r h, helfferDbarTwice g χ b y=0)
    {K : ℂ → ℂ → ℂ}
    (hK : ∀ p ∈ D, DifferentiableOn ℂ (K ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) {z | z.im ≠ 0}) :
    let D' := Icc a b ×ˢ Icc r h
    deformedShiftVarianceContourAreaPair f g χ D D' (fun z w => deriv (K z) w) =
      -deformedShiftVarianceContourAreaPair f (deriv g) χ D D' K := by
  intro D'
  simp_rw [deformedShiftVarianceContourAreaPair_eq_nested]
  rw [← integral_neg]
  apply setIntegral_congr_fun hD
  intro p hp
  let z := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hIBP := integral_helfferDbarTwice_mul_deriv_holomorphic_rectangle (χ:=χ)
    hg hχ hab hN (hK p hp)
  have hEnd : (∫ y in Icc r h, helfferDbarTwice g χ b y*K z ((b:ℂ)+(y:ℂ)*Complex.I)-
      helfferDbarTwice g χ a y*K z ((a:ℂ)+(y:ℂ)*Complex.I))=0 := by
    calc
      _ = ∫ _y in Icc r h, (0:ℂ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        simp only [ha y hy,hb y hy,zero_mul,sub_self]
      _ = _ := by simp
  dsimp only at hIBP
  change (∫ p' in D', helfferDbarTwice g χ p'.1 p'.2*
      deriv (K z) ((p'.1:ℂ)+(p'.2:ℂ)*Complex.I)) = _ at hIBP
  rw [hEnd,zero_sub] at hIBP
  change helfferDbarTwice f χ p.1 p.2 *
      (∫ q in D', helfferDbarTwice g χ q.1 q.2 *
        deriv (K z) ((q.1:ℂ)+(q.2:ℂ)*Complex.I)) =
    -(helfferDbarTwice f χ p.1 p.2 *
      ∫ q in D', helfferDbarTwice (deriv g) χ q.1 q.2 *
        K z ((q.1:ℂ)+(q.2:ℂ)*Complex.I))
  rw [hIBP,mul_neg]

private theorem areaPair_congr_kernel {f g χ : ℝ → ℝ} {D D' : Set (ℝ × ℝ)}
    (hD : MeasurableSet D) (hD' : MeasurableSet D') {K K' : ℂ → ℂ → ℂ}
    (h : let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
      ∀ p ∈ D, ∀ q ∈ D', K (z p) (z q) = K' (z p) (z q)) :
    deformedShiftVarianceContourAreaPair f g χ D D' K =
      deformedShiftVarianceContourAreaPair f g χ D D' K' := by
  unfold deformedShiftVarianceContourAreaPair
  apply setIntegral_congr_fun hD
  intro p hp
  apply setIntegral_congr_fun hD'
  intro q hq
  have hEq := h p hp q hq
  dsimp only at hEq ⊢
  rw [hEq]

private theorem areaPair_neg_kernel {f g χ : ℝ → ℝ} {D D' : Set (ℝ × ℝ)} {L : ℂ → ℂ → ℂ} :
    deformedShiftVarianceContourAreaPair f g χ D D' (fun z w => -L z w) =
      -deformedShiftVarianceContourAreaPair f g χ D D' L := by
  simp only [deformedShiftVarianceContourAreaPair,mul_neg,integral_neg]

set_option maxHeartbeats 500000 in
theorem deformedShiftVarianceContourAreaPair_eq_neg_primitive_of_endpoints
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hχ : ContDiff ℝ 1 χ)
    {a b r h r' h' : ℝ} (hab : a ≤ b)
    (hN : ∀ y ∈ Icc r h, y ≠ 0) (hN' : ∀ y ∈ Icc r' h', y ≠ 0)
    (ha : ∀ y ∈ Icc r h ∪ Icc r' h', helfferDbarTwice f χ a y=0)
    (hb : ∀ y ∈ Icc r h ∪ Icc r' h', helfferDbarTwice f χ b y=0)
    {K P L : ℂ → ℂ → ℂ}
    (hP : let S := {z : ℂ | z.im ≠ 0}; DifferentiableOn ℂ (uncurry P) (S ×ˢ S))
    (hL : let S := {z : ℂ | z.im ≠ 0}; ContinuousOn (uncurry L) (S ×ˢ S))
    (hK : ∀ {z w : ℂ}, z.im ≠ 0 → w.im ≠ 0 → K z w = deriv (P z) w)
    (hDeri : ∀ {z w : ℂ}, z.im ≠ 0 → w.im ≠ 0 →
      HasDerivAt (fun v => L v w) (-P z w) z) :
    let D := Icc a b ×ˢ Icc r h
    let D' := Icc a b ×ˢ Icc r' h'
    deformedShiftVarianceContourAreaPair f f χ D D' K =
      -deformedShiftVarianceContourAreaPair (deriv f) (deriv f) χ D D' L := by
  intro D D'
  let S := {z : ℂ | z.im ≠ 0}
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hD : MeasurableSet D := measurableSet_Icc.prod measurableSet_Icc
  have hD' : MeasurableSet D' := measurableSet_Icc.prod measurableSet_Icc
  have hDC : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hDC' : IsCompact D' := isCompact_Icc.prod isCompact_Icc
  have hzC : Continuous z := by unfold z; fun_prop
  have hz (p : ℝ × ℝ) (hp : p ∈ D) : z p ∈ S := by simpa [z,S,Complex.mul_im] using hN p.2 hp.2
  have hw (q : ℝ × ℝ) (hq : q ∈ D') : z q ∈ S := by simpa [z,S,Complex.mul_im] using hN' q.2 hq.2
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hf' : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hPD (p : ℝ × ℝ) (hp : p ∈ D) : DifferentiableOn ℂ (P (z p)) S :=
    hP.comp ((differentiableOn_const (c:=z p) (s:=S)).prodMk differentiableOn_id)
      (fun _ hq => ⟨hz p hp,hq⟩)
  have hPF : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => P (z p.1) (z p.2)) (D ×ˢ D') :=
    hP.continuousOn.comp ((hzC.comp continuous_fst).prodMk (hzC.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hz p.1 hp.1,hw p.2 hp.2⟩)
  have hLF : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => L (z p.2) (z p.1)) (D' ×ˢ D) :=
    hL.comp ((hzC.comp continuous_snd).prodMk (hzC.comp continuous_fst)).continuousOn
      (fun p hp => ⟨hz p.2 hp.2,hw p.1 hp.1⟩)
  have hLD (p : ℝ × ℝ) (hp : p ∈ D') : DifferentiableOn ℂ (fun v => -L v (z p)) S :=
    fun v hv => ((hDeri hv (hw p hp)).neg).differentiableAt.differentiableWithinAt
  have hFirst : deformedShiftVarianceContourAreaPair f f χ D D' K =
      deformedShiftVarianceContourAreaPair f f χ D D' (fun z w => deriv (P z) w) :=
    areaPair_congr_kernel hD hD' fun p hp q hq => hK (hz p hp) (hw q hq)
  have hSecond : deformedShiftVarianceContourAreaPair (deriv f) f χ D' D (fun z w => P w z) =
      deformedShiftVarianceContourAreaPair (deriv f) f χ D' D
        (fun z w => deriv (fun v => -L v z) w) := by
    apply areaPair_congr_kernel hD' hD
    intro chart p hp q hq
    change P (z q) (z p) = deriv (fun v => -L v (z p)) (z q)
    have hDer := ((hDeri (hz q hq) (hw p hp)).neg).deriv
    change deriv (fun v => -L v (z p)) (z q) = -(-P (z q) (z p)) at hDer
    simpa only [neg_neg] using hDer.symm
  have hIBP₁ :
      deformedShiftVarianceContourAreaPair f f χ D D' (fun z w => deriv (P z) w) =
        -deformedShiftVarianceContourAreaPair f (deriv f) χ D D' P :=
    deformedShiftVarianceContourAreaPair_deriv_second_eq_neg_of_endpoints
      (f:=f) (D:=D) hf hχ hD hab hN'
      (fun y hy => ha y (Or.inr hy)) (fun y hy => hb y (Or.inr hy)) hPD
  have hSwap₁ : deformedShiftVarianceContourAreaPair f (deriv f) χ D D' P =
      deformedShiftVarianceContourAreaPair (deriv f) f χ D' D (fun z w => P w z) :=
    deformedShiftVarianceContourAreaPair_swap hf₂ hf' hχ hDC hDC' hPF
  have hIBP₂ :
      deformedShiftVarianceContourAreaPair (deriv f) f χ D' D
        (fun z w => deriv (fun v => -L v z) w) =
        -deformedShiftVarianceContourAreaPair (deriv f) (deriv f) χ D' D
          (fun z w => -L w z) :=
    deformedShiftVarianceContourAreaPair_deriv_second_eq_neg_of_endpoints
      (f:=deriv f) (D:=D') hf hχ hD' hab hN
      (fun y hy => ha y (Or.inl hy)) (fun y hy => hb y (Or.inl hy)) hLD
  have hSwap₂ : deformedShiftVarianceContourAreaPair (deriv f) (deriv f) χ D' D (fun z w => L w z) =
      deformedShiftVarianceContourAreaPair (deriv f) (deriv f) χ D D' L :=
    deformedShiftVarianceContourAreaPair_swap hf' hf' hχ hDC' hDC hLF
  calc
    _ = -deformedShiftVarianceContourAreaPair f (deriv f) χ D D' P := hFirst.trans hIBP₁
    _ = -deformedShiftVarianceContourAreaPair (deriv f) f χ D' D
        (fun z w => deriv (fun v => -L v z) w) :=
      congrArg Neg.neg (hSwap₁.trans hSecond)
    _ = deformedShiftVarianceContourAreaPair (deriv f) (deriv f) χ D' D
        (fun z w => -L w z) := (congrArg Neg.neg hIBP₂).trans (neg_neg _)
    _ = -deformedShiftVarianceContourAreaPair (deriv f) (deriv f) χ D' D (fun z w => L w z) :=
      areaPair_neg_kernel
    _ = _ := congrArg Neg.neg hSwap₂

theorem deformedShiftVarianceContourAreaPair_actual_eq_neg_log_of_endpoints
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n) {t : ℝ} (ht : 0 < t)
    {f χ : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hχ : ContDiff ℝ 1 χ)
    {a b r h r' h' : ℝ} (hab : a ≤ b)
    (hN : ∀ y ∈ Icc r h, y ≠ 0) (hN' : ∀ y ∈ Icc r' h', y ≠ 0)
    (ha : ∀ y ∈ Icc r h ∪ Icc r' h', helfferDbarTwice f χ a y=0)
    (hb : ∀ y ∈ Icc r h ∪ Icc r' h', helfferDbarTwice f χ b y=0) :
    let D := Icc a b ×ˢ Icc r h
    let D' := Icc a b ×ˢ Icc r' h'
    deformedShiftVarianceContourAreaPair f f χ D D' (deformedShiftVarianceContourActual u t) =
      -deformedShiftVarianceContourAreaPair (deriv f) (deriv f) χ D D'
        (deformedShiftVarianceContourLog u t) :=
  deformedShiftVarianceContourAreaPair_eq_neg_primitive_of_endpoints
    (P:=deformedShiftVarianceContourPrimitive u t) hf hχ hab hN hN' ha hb
    (differentiableOn_deformedShiftVarianceContourKernels hn u ht).1
    (analyticOnNhd_uncurry_deformedShiftVarianceContourLog hn u ht).continuousOn
    (deformedShiftVarianceContourActual_eq_deriv hn u ht)
    (hasDerivAt_deformedShiftVarianceContourLog_first hn u ht)

end LevyProbe
