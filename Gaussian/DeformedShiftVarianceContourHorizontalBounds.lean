module

public import Gaussian.DeformedShiftVarianceContourHorizontalPairFilter
public import Gaussian.DeformedShiftVarianceContourLogEdgeBounds

/-! An edge bound needs only the kernel on the portion of the product
rectangle where both real derivative weights are nonzero. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Function

namespace LevyProbe

theorem norm_integral_restrict_realWeightedKernel_le
    {g : ℝ → ℝ} (hg : Integrable g) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {K : ℝ × ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ p ∈ S, g p.1 ≠ 0 → g p.2 ≠ 0 → ‖K p‖ ≤ M) :
    ‖∫ p in S, (g p.1:ℂ)*(g p.2:ℂ)*K p‖ ≤ M*(∫ x, |g x|)^2 := by
  let B (p : ℝ × ℝ) := M*(|g p.1| *|g p.2|)
  have hI : Integrable B := by
    rw [Measure.volume_eq_prod]
    exact (hg.abs.mul_prod hg.abs).const_mul M
  calc
    _ ≤ ∫ p in S, B p := by
      apply norm_integral_le_of_norm_le hI.integrableOn
      filter_upwards [ae_restrict_mem hS] with p hp
      by_cases h₁ : g p.1 = 0
      · simp [h₁,B]
      by_cases h₂ : g p.2 = 0
      · simp [h₂,B]
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,B]
      exact (mul_le_mul_of_nonneg_left (hB p hp h₁ h₂)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (mul_comm _ M)
    _ ≤ ∫ p, B p := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun p => mul_nonneg hM (mul_nonneg (abs_nonneg _) (abs_nonneg _)))) hI
    _ = _ := by
      unfold B
      rw [integral_const_mul,Measure.volume_eq_prod,
        integral_prod_mul (fun x : ℝ => |g x|) (fun x : ℝ => |g x|)]
      ring

theorem deformedShiftVarianceContourHorizontalPair_eq_filtered_setIntegral
    {g χ : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hχ : Continuous χ)
    {a b y v : ℝ} (hab : a ≤ b) (hy : y ≠ 0) (hv : v ≠ 0)
    (ha : g a=0) (hb : g b=0) {K : ℂ → ℂ → ℂ}
    (hK : let S := {z : ℂ | z.im ≠ 0}; AnalyticOnNhd ℂ (uncurry K) (S ×ˢ S)) :
    let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    let w (x : ℝ) := (x:ℂ)+(v:ℂ)*Complex.I
    deformedShiftVarianceContourHorizontalPair g g χ a b y v K =
      ((χ y:ℂ)*(χ v:ℂ))*(∫ p in Icc a b ×ˢ Icc a b, (g p.1:ℂ)*(g p.2:ℂ)*
        deformedShiftVarianceContourFilteredKernel K (z p.1) (w p.2)) := by
  intro z w
  rw [deformedShiftVarianceContourHorizontalPair_eq_filtered hg hχ hab hy hv ha hb hK]
  let F (p : ℝ × ℝ) := (g p.1:ℂ)*(g p.2:ℂ)*
    deformedShiftVarianceContourFilteredKernel K (z p.1) (w p.2)
  have hZ : Continuous z := by unfold z; fun_prop
  have hW : Continuous w := by unfold w; fun_prop
  have hKC : Continuous (fun p : ℝ × ℝ => deformedShiftVarianceContourFilteredKernel K (z p.1) (w p.2)) :=
    (continuousOn_uncurry_deformedShiftVarianceContourFilteredKernel hK).comp_continuous
      ((hZ.comp continuous_fst).prodMk (hW.comp continuous_snd))
      (fun p => ⟨by simpa [z,Complex.mul_im] using hy,by simpa [w,Complex.mul_im] using hv⟩)
  have hFC : Continuous F :=
    (((Complex.continuous_ofReal.comp hg.continuous).comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp hg.continuous).comp continuous_snd)).mul hKC
  have hI : Integrable F ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hFC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  congr 1
  change (∫ x in Icc a b, ∫ x' in Icc a b, F (x,x')) = ∫ p in Icc a b ×ˢ Icc a b, F p
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod F hI]

theorem norm_deformedShiftVarianceContourHorizontalPair_le
    {g χ : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgI : Integrable g) (hχ : Continuous χ)
    {a b y v : ℝ} (hab : a ≤ b) (hy : y ≠ 0) (hv : v ≠ 0)
    (ha : g a=0) (hb : g b=0) {K : ℂ → ℂ → ℂ}
    (hK : let S := {z : ℂ | z.im ≠ 0}; AnalyticOnNhd ℂ (uncurry K) (S ×ˢ S))
    (hχy : |χ y| ≤ 1) (hχv : |χ v| ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ p ∈ Icc a b ×ˢ Icc a b, g p.1 ≠ 0 → g p.2 ≠ 0 →
      ‖deformedShiftVarianceContourFilteredKernel K ((p.1:ℂ)+(y:ℂ)*Complex.I)
        ((p.2:ℂ)+(v:ℂ)*Complex.I)‖ ≤ M) :
    ‖deformedShiftVarianceContourHorizontalPair g g χ a b y v K‖ ≤ M*(∫ x, |g x|)^2 := by
  rw [deformedShiftVarianceContourHorizontalPair_eq_filtered_setIntegral hg hχ hab hy hv ha hb hK,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hScale : |χ y| *|χ v| ≤ 1 := by
    exact (mul_le_mul hχy hχv (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_of_le_one_left (norm_nonneg _) hScale).trans
    (norm_integral_restrict_realWeightedKernel_le hgI (measurableSet_Icc.prod measurableSet_Icc) hM hB)

theorem norm_deformedShiftVarianceContourHorizontalPair_sub_le
    {g χ : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgI : Integrable g) (hχ : Continuous χ)
    {a b c d y v : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hSub : Icc c d ⊆ Icc a b)
    (hy : y ≠ 0) (hv : v ≠ 0) (ha : g a=0) (hb : g b=0) (hc : g c=0) (hd : g d=0)
    {K : ℂ → ℂ → ℂ}
    (hK : let S := {z : ℂ | z.im ≠ 0}; AnalyticOnNhd ℂ (uncurry K) (S ×ˢ S))
    (hχy : |χ y| ≤ 1) (hχv : |χ v| ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ p ∈ (Icc a b ×ˢ Icc a b) \ (Icc c d ×ˢ Icc c d),
      g p.1 ≠ 0 → g p.2 ≠ 0 →
      ‖deformedShiftVarianceContourFilteredKernel K ((p.1:ℂ)+(y:ℂ)*Complex.I)
        ((p.2:ℂ)+(v:ℂ)*Complex.I)‖ ≤ M) :
    ‖deformedShiftVarianceContourHorizontalPair g g χ a b y v K -
      deformedShiftVarianceContourHorizontalPair g g χ c d y v K‖ ≤ M*(∫ x, |g x|)^2 := by
  rw [deformedShiftVarianceContourHorizontalPair_eq_filtered_setIntegral hg hχ hab hy hv ha hb hK,
    deformedShiftVarianceContourHorizontalPair_eq_filtered_setIntegral hg hχ hcd hy hv hc hd hK,
    ← mul_sub,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
  let w (x : ℝ) := (x:ℂ)+(v:ℂ)*Complex.I
  let F (p : ℝ × ℝ) := (g p.1:ℂ)*(g p.2:ℂ)*
    deformedShiftVarianceContourFilteredKernel K (z p.1) (w p.2)
  let A := Icc a b ×ˢ Icc a b
  let C := Icc c d ×ˢ Icc c d
  have hZ : Continuous z := by unfold z; fun_prop
  have hW : Continuous w := by unfold w; fun_prop
  have hKC : Continuous (fun p : ℝ × ℝ => deformedShiftVarianceContourFilteredKernel K (z p.1) (w p.2)) :=
    (continuousOn_uncurry_deformedShiftVarianceContourFilteredKernel hK).comp_continuous
      ((hZ.comp continuous_fst).prodMk (hW.comp continuous_snd))
      (fun p => ⟨by simpa [z,Complex.mul_im] using hy,by simpa [w,Complex.mul_im] using hv⟩)
  have hFC : Continuous F :=
    (((Complex.continuous_ofReal.comp hg.continuous).comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp hg.continuous).comp continuous_snd)).mul hKC
  have hI : IntegrableOn F A := hFC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hC : MeasurableSet C := measurableSet_Icc.prod measurableSet_Icc
  have hAC : C ⊆ A := fun _ hp => ⟨hSub hp.1,hSub hp.2⟩
  change |χ y| *|χ v| *‖(∫ p in A, F p)-(∫ p in C, F p)‖ ≤ _
  rw [← setIntegral_sdiff hC hI hAC]
  have hScale : |χ y| *|χ v| ≤ 1 := (mul_le_mul hχy hχv (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_of_le_one_left (norm_nonneg _) hScale).trans
    (norm_integral_restrict_realWeightedKernel_le hgI ((measurableSet_Icc.prod measurableSet_Icc).diff hC) hM hB)

end LevyProbe
