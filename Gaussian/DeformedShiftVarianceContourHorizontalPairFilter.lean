module

public import Gaussian.DeformedShiftVarianceContourBothHorizontals
public import Gaussian.DeformedShiftVarianceContourHorizontalFilter

/-! After horizontal integration by parts only the real first-derivative
weights remain, and both fixed physical heights stay in the kernel. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace LevyProbe

set_option maxHeartbeats 900000 in
theorem deformedShiftVarianceContourHorizontalPair_eq_filtered
    {g χ : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hχ : Continuous χ)
    {a b y v : ℝ} (hab : a ≤ b) (hy : y ≠ 0) (hv : v ≠ 0)
    (ha : g a=0) (hb : g b=0) {K : ℂ → ℂ → ℂ}
    (hK : let S := {z : ℂ | z.im ≠ 0}; AnalyticOnNhd ℂ (uncurry K) (S ×ˢ S)) :
    let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
    let w (x : ℝ) := (x:ℂ)+(v:ℂ)*Complex.I
    deformedShiftVarianceContourHorizontalPair g g χ a b y v K =
      ((χ y:ℂ)*(χ v:ℂ))*(∫ x in Icc a b, ∫ x' in Icc a b, (g x:ℂ)*(g x':ℂ)*
        deformedShiftVarianceContourFilteredKernel K (z x) (w x')) := by
  intro z w
  let S := {z : ℂ | z.im ≠ 0}
  let Y := (y:ℂ)*Complex.I
  let V := (v:ℂ)*Complex.I
  let F (x : ℝ) := helfferAlmostAnalytic g χ x y
  let G (x : ℝ) := helfferAlmostAnalytic g χ x v
  let P (z' w' : ℂ) := K z' w'-Y*deriv (fun q => K q w') z'
  let W (x x' : ℝ) := F x*G x'*K (z x) (w x')
  let W' (x x' : ℝ) := (g x:ℂ)*G x'*P (z x) (w x')
  let M (x x' : ℝ) := (g x:ℂ)*(g x':ℂ)*deformedShiftVarianceContourFilteredKernel K (z x) (w x')
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  have hS : IsOpen S := isOpen_ne_fun Complex.continuous_im continuous_const
  have hz (x : ℝ) : z x ∈ S := by simpa [z,S,Complex.mul_im] using hy
  have hw (x : ℝ) : w x ∈ S := by simpa [w,S,Complex.mul_im] using hv
  have hZ : Continuous z := by unfold z; fun_prop
  have hW : Continuous w := by unfold w; fun_prop
  have hKz (x : ℝ) : DifferentiableOn ℂ (fun q => K q (w x)) S :=
    hK.differentiableOn.comp (differentiableOn_id.prodMk (differentiableOn_const (c:=w x) (s:=S)))
      (fun _ hq => ⟨hq,hw x⟩)
  have hKw (x : ℝ) : DifferentiableOn ℂ (K (z x)) S :=
    hK.differentiableOn.comp ((differentiableOn_const (c:=z x) (s:=S)).prodMk differentiableOn_id)
      (fun _ hq => ⟨hz x,hq⟩)
  have hKZ := analyticOnNhd_deriv_prod_first (hS.prod hS) hK
  have hKZw (x : ℝ) : DifferentiableOn ℂ (fun q => deriv (fun u => K u q) (z x)) S :=
    hKZ.differentiableOn.comp ((differentiableOn_const (c:=z x) (s:=S)).prodMk differentiableOn_id)
      (fun _ hq => ⟨hz x,hq⟩)
  have hY : DifferentiableOn ℂ (fun _ : ℂ => Y) S := differentiableOn_const Y
  have hP (x : ℝ) : DifferentiableOn ℂ (P (z x)) S :=
    (hKw x).sub (hY.mul (hKZw x))
  have hKC : Continuous (fun p : ℝ × ℝ => K (z p.1) (w p.2)) :=
    hK.continuousOn.comp_continuous ((hZ.comp continuous_fst).prodMk (hW.comp continuous_snd))
      (fun p => ⟨hz p.1,hw p.2⟩)
  have hKZC : Continuous (fun p : ℝ × ℝ => deriv (fun q => K q (w p.2)) (z p.1)) :=
    hKZ.continuousOn.comp_continuous ((hZ.comp continuous_fst).prodMk (hW.comp continuous_snd))
      (fun p => ⟨hz p.1,hw p.2⟩)
  have hPC : Continuous (fun p : ℝ × ℝ => P (z p.1) (w p.2)) :=
    hKC.sub (continuous_const.mul hKZC)
  have hFC : Continuous F := (continuous_uncurry_helfferAlmostAnalytic hg hχ).comp
    (continuous_id.prodMk continuous_const)
  have hGC : Continuous G := (continuous_uncurry_helfferAlmostAnalytic hg hχ).comp
    (continuous_id.prodMk continuous_const)
  have hWI : Integrable (uncurry W) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact ((((hFC.comp continuous_fst).mul (hGC.comp continuous_snd)).mul hKC).continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hWI' : Integrable (uncurry W') (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (((((Complex.continuous_ofReal.comp hg.continuous).comp continuous_fst).mul
      (hGC.comp continuous_snd)).mul hPC).continuousOn).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hFirst (x' : ℝ) : (∫ x, W x x' ∂μ) = (χ y:ℂ)*(∫ x, W' x x' ∂μ) := by
    have hL := integral_Icc_helfferAlmostAnalytic_filter (χ:=χ) hg₁ hab hy ha hb (hKz x')
    dsimp only at hL
    simp only [W,W',mul_right_comm _ (G x'),integral_mul_const]
    change (∫ x in Icc a b, F x*K (z x) (w x'))*G x' =
      (χ y:ℂ)*((∫ x in Icc a b, (g x:ℂ)*P (z x) (w x'))*G x')
    change (∫ x in Icc a b, F x*K (z x) (w x')) =
      (χ y:ℂ)*(∫ x in Icc a b, (g x:ℂ)*P (z x) (w x')) at hL
    rw [hL,mul_assoc]
  have hSecond (x : ℝ) : (∫ x', W' x x' ∂μ) = (χ v:ℂ)*(∫ x', M x x' ∂μ) := by
    have hL := integral_Icc_helfferAlmostAnalytic_filter (χ:=χ) hg₁ hab hv ha hb (hP x)
    dsimp only at hL
    have hEq (x' : ℝ) : P (z x) (w x')-V*deriv (P (z x)) (w x') =
        deformedShiftVarianceContourFilteredKernel K (z x) (w x') := by
      have h₁ := ((hKw x (w x') (hw x')).differentiableAt (hS.mem_nhds (hw x'))).hasDerivAt
      have h₂ := ((hKZw x (w x') (hw x')).differentiableAt (hS.mem_nhds (hw x'))).hasDerivAt
      have hD : deriv (P (z x)) (w x') =
          deriv (K (z x)) (w x')-Y*deriv (fun q => deriv (fun u => K u q) (z x)) (w x') :=
        (h₁.sub (h₂.const_mul Y)).deriv
      rw [hD]
      unfold deformedShiftVarianceContourFilteredKernel P V Y
      have hzi : (z x).im=y := by simp [z,Complex.mul_im]
      have hwi : (w x').im=v := by simp [w,Complex.mul_im]
      rw [hzi,hwi]
      ring
    simp only [W',M,mul_assoc,integral_const_mul]
    change (g x:ℂ)*(∫ x' in Icc a b, G x'*P (z x) (w x')) =
      (χ v:ℂ)*((g x:ℂ)*(∫ x' in Icc a b, (g x':ℂ)*
        deformedShiftVarianceContourFilteredKernel K (z x) (w x')))
    change (∫ x' in Icc a b, G x'*P (z x) (w x')) =
      (χ v:ℂ)*(∫ x' in Icc a b, (g x':ℂ)*
        (P (z x) (w x')-V*deriv (P (z x)) (w x'))) at hL
    simp_rw [hEq] at hL
    rw [hL]
    ring
  change (∫ x, ∫ x', W x x' ∂μ ∂μ) =
    ((χ y:ℂ)*(χ v:ℂ))*(∫ x, ∫ x', M x x' ∂μ ∂μ)
  rw [integral_integral_swap hWI]
  simp_rw [hFirst,integral_const_mul]
  rw [← integral_integral_swap hWI']
  simp_rw [hSecond,integral_const_mul]
  ring

end LevyProbe
