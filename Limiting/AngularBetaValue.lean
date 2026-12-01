module

public import Limiting.AngularBetaOperator
public import Limiting.AngularBetaMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Boundedness and dominated convergence for the compensated beta value integral. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

attribute [local fun_prop] measurable_rpow_const

/-- The pointwise cap and the weighted path estimate needed for value convergence. -/
structure AngularBetaValueBounds (β x cap path : ℝ) (K : ℝ → ℂ) : Prop where
  measurable : Measurable K
  norm_le : ∀ v, ‖K v‖ ≤ cap
  path_le : ∀ l ∈ Ioo (0:ℝ) 1,
    (∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v * ‖K v-K (angularBetaArgument x v l)‖) ≤ path*l

private def angularBetaLambdaWeight (β l : ℝ) : ℝ := l^(-1-β)*(1-l)^(β-1)

private def angularBetaCompensation (β : ℝ) (K : ℝ → ℂ) (x v l : ℝ) : ℂ :=
  K v-((1-l)^β : ℝ) • K (angularBetaArgument x v l)

private def angularBetaValueKernel (β : ℝ) (K : ℝ → ℂ) (x : ℝ) (vl : ℝ × ℝ) : ℂ :=
  angularBetaWeight β β vl.1 • (angularBetaLambdaWeight β vl.2 • angularBetaCompensation β K x vl.1 vl.2)

private theorem measurable_angularBetaValueKernel {β x : ℝ} {K : ℝ → ℂ} (hK : Measurable K) :
    Measurable (angularBetaValueKernel β K x) := by
  have hW : Measurable (angularBetaWeight β β) := measurable_angularBetaWeight β β
  unfold angularBetaValueKernel angularBetaLambdaWeight angularBetaCompensation angularBetaArgument
  fun_prop

private theorem angularBetaLambdaWeight_nonneg {β l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1) :
    0 ≤ angularBetaLambdaWeight β l := by
  unfold angularBetaLambdaWeight
  exact mul_nonneg (Real.rpow_nonneg hl.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hl.2.le) _)

private theorem norm_angularBetaCompensation_le {β x cap path : ℝ} {K : ℝ → ℂ}
    (hβ : 0 < β) (hK : AngularBetaValueBounds β x cap path K) {l : ℝ}
    (hl : l ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    ‖angularBetaCompensation β K x v l‖ ≤ 2*cap := by
  have hL : 0 ≤ 1-l := sub_nonneg.mpr hl.2.le
  have hL₁ : 1-l ≤ 1 := sub_le_self _ hl.1.le
  have hc := Real.rpow_nonneg hL β
  have hc₁ := (Real.rpow_le_rpow hL hL₁ hβ.le).trans_eq (Real.one_rpow _)
  unfold angularBetaCompensation
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hc]
  exact (add_le_add (hK.norm_le _) ((mul_le_of_le_one_left (norm_nonneg _) hc₁).trans (hK.norm_le _))).trans_eq (by ring)

private theorem norm_angularBetaCompensation_le_path {β x cap path : ℝ} {K : ℝ → ℂ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hK : AngularBetaValueBounds β x cap path K) {l : ℝ}
    (hl : l ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    ‖angularBetaCompensation β K x v l‖ ≤ ‖K v-K (angularBetaArgument x v l)‖+cap*l := by
  let a := (1-l)^β
  let Y := K (angularBetaArgument x v l)
  have hL : 0 < 1-l := sub_pos.mpr hl.2
  have hL₁ : 1-l ≤ 1 := sub_le_self _ hl.1.le
  have ha₁ : a ≤ 1 := (Real.rpow_le_rpow hL.le hL₁ hβ.le).trans_eq (Real.one_rpow _)
  have haL : 1-l ≤ a := by
    rw [← Real.rpow_one (1-l)]
    exact Real.rpow_le_rpow_of_exponent_ge hL hL₁ hβ₁.le
  have hEq : K v-a • Y = (K v-Y)+(1-a) • Y := by rw [sub_smul,one_smul]; abel
  change ‖K v-a • Y‖ ≤ ‖K v-Y‖+cap*l
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha₁),mul_comm cap]
  exact mul_le_mul (by linarith) (hK.norm_le _) (norm_nonneg _) hl.1.le

private theorem integrable_angularBetaValueKernel_slice {β x cap path : ℝ} {K : ℝ → ℂ}
    (hβ : 0 < β) (hK : AngularBetaValueBounds β x cap path K) {l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun v => angularBetaValueKernel β K x (v,l)) (Ioo (0:ℝ) 1) := by
  let B := angularBetaWeight β β
  let L := angularBetaLambdaWeight β l
  have hI : IntegrableOn B (Ioo (0:ℝ) 1) := integrableOn_angularBetaWeight hβ hβ
  have hM : Measurable (fun v => angularBetaValueKernel β K x (v,l)) :=
    (measurable_angularBetaValueKernel hK.measurable).comp measurable_prodMk_right
  refine (hI.mul_const (L*(2*cap))).mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  change ‖B v • (L • angularBetaCompensation β K x v l)‖ ≤ B v*(L*(2*cap))
  have hB : 0 ≤ B v := angularBetaWeight_nonneg hv
  have hL : 0 ≤ L := angularBetaLambdaWeight_nonneg hl
  simp only [norm_smul,Real.norm_of_nonneg hB,Real.norm_of_nonneg hL]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_angularBetaCompensation_le hβ hK hl v) hL) hB

private def angularBetaValueEnvelope (β cap path l : ℝ) : ℝ :=
  (path+cap*(∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v))*angularBetaWeight (1-β) β l

private theorem integrable_angularBetaValueEnvelope {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (cap path : ℝ) : IntegrableOn (angularBetaValueEnvelope β cap path) (Ioo (0:ℝ) 1) :=
  (integrableOn_angularBetaWeight (sub_pos.mpr hβ₁) hβ).const_mul _

private theorem integral_norm_angularBetaValueKernel_slice_le {β x cap path : ℝ} {K : ℝ → ℂ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hK : AngularBetaValueBounds β x cap path K)
    {l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1) :
    (∫ v in Ioo (0:ℝ) 1, ‖angularBetaValueKernel β K x (v,l)‖) ≤ angularBetaValueEnvelope β cap path l := by
  let B := angularBetaWeight β β
  let L := angularBetaLambdaWeight β l
  let Q (v : ℝ) := ‖K v-K (angularBetaArgument x v l)‖
  let m := ∫ v in Ioo (0:ℝ) 1, B v
  have hL : 0 ≤ L := angularBetaLambdaWeight_nonneg hl
  have hB : IntegrableOn B (Ioo (0:ℝ) 1) := integrableOn_angularBetaWeight hβ hβ
  have hQI : IntegrableOn (fun v => B v*Q v) (Ioo (0:ℝ) 1) := by
    have hA : Measurable (fun v => angularBetaArgument x v l) := by unfold angularBetaArgument; fun_prop
    have hM : Measurable (fun v => B v*Q v) := (measurable_angularBetaWeight β β).mul
      (hK.measurable.sub (hK.measurable.comp hA)).norm
    refine (hB.mul_const (2*cap)).mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hBv : 0 ≤ B v := angularBetaWeight_nonneg hv
    rw [Real.norm_of_nonneg (mul_nonneg hBv (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      ((add_le_add (hK.norm_le _) (hK.norm_le _)).trans_eq (by ring))) hBv
  have hCap : ∀ᵐ v ∂volume.restrict (Ioo (0:ℝ) 1), ‖angularBetaValueKernel β K x (v,l)‖ ≤
      L*(B v*Q v+(cap*l)*B v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hBv : 0 ≤ B v := angularBetaWeight_nonneg hv
    change ‖B v • (L • angularBetaCompensation β K x v l)‖ ≤ _
    simp only [norm_smul,Real.norm_of_nonneg hBv,Real.norm_of_nonneg hL]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_angularBetaCompensation_le_path hβ hβ₁ hK hl v) hL) hBv
    exact h.trans_eq (by ring)
  have hPath : (∫ v in Ioo (0:ℝ) 1, B v*Q v) ≤ path*l := hK.path_le l hl
  calc
    _ ≤ ∫ v in Ioo (0:ℝ) 1, L*(B v*Q v+(cap*l)*B v) :=
      integral_mono_ae (integrable_angularBetaValueKernel_slice hβ hK hl).norm
        ((hQI.add (hB.const_mul _)).const_mul L) hCap
    _ = L*((∫ v in Ioo (0:ℝ) 1, B v*Q v)+(cap*l)*m) := by
      rw [integral_const_mul,integral_add hQI (hB.const_mul _),integral_const_mul]
    _ ≤ L*(path*l+(cap*l)*m) := mul_le_mul_of_nonneg_left (add_le_add hPath le_rfl) hL
    _ = _ := by
      have hPow : L*l = angularBetaWeight (1-β) β l := by
        unfold L angularBetaLambdaWeight angularBetaWeight
        rw [mul_right_comm]
        congr 1
        calc
          _ = l^(-1-β)*l^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hl.1]; congr 1; ring
      change _ = (path+cap*m)*angularBetaWeight (1-β) β l
      rw [← hPow]
      ring

private theorem integrable_angularBetaValueKernel {β x cap path : ℝ} {K : ℝ → ℂ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hK : AngularBetaValueBounds β x cap path K) :
    let ν := volume.restrict (Ioo (0:ℝ) 1)
    Integrable (angularBetaValueKernel β K x) (ν.prod ν) := by
  intro ν
  have hM := (measurable_angularBetaValueKernel (β := β) (x := x) hK.measurable).stronglyMeasurable
  refine (integrable_prod_iff' hM.aestronglyMeasurable).2 ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact integrable_angularBetaValueKernel_slice hβ hK hl
  · refine (integrable_angularBetaValueEnvelope hβ hβ₁ cap path).mono'
      (hM.norm.prod_swap.integral_prod_right' (ν := ν)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact integral_norm_angularBetaValueKernel_slice_le hβ hβ₁ hK hl

private theorem angularBetaOperator_eq_productIntegral {β x : ℝ} {K : ℝ → ℂ}
    (hI : let ν := volume.restrict (Ioo (0:ℝ) 1); Integrable (angularBetaValueKernel β K x) (ν.prod ν)) :
    let ν := volume.restrict (Ioo (0:ℝ) 1)
    angularBetaOperator β K x = ((Real.Gamma β : ℂ)^2)⁻¹ * ∫ vl, angularBetaValueKernel β K x vl ∂ν.prod ν := by
  intro ν
  unfold angularBetaOperator angularBetaIncrement
  rw [integral_prod (angularBetaValueKernel β K x) hI]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun v => (integral_smul (angularBetaWeight β β v)
    (fun l => angularBetaLambdaWeight β l • angularBetaCompensation β K x v l)).symm

private theorem angularBetaOperator_eq_integral_swap {β x cap path : ℝ} {K : ℝ → ℂ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hK : AngularBetaValueBounds β x cap path K) :
    angularBetaOperator β K x = ((Real.Gamma β : ℂ)^2)⁻¹ *
      ∫ l in Ioo (0:ℝ) 1, ∫ v in Ioo (0:ℝ) 1, angularBetaValueKernel β K x (v,l) := by
  have hI := integrable_angularBetaValueKernel hβ hβ₁ hK
  rw [angularBetaOperator_eq_productIntegral hI,integral_prod_symm (angularBetaValueKernel β K x) hI]

/-- The compensated beta integral is linear on bounded inputs with integrable
weighted increments. -/
theorem angularBetaOperator_sub_of_valueBounds {β x capF pathF capG pathG : ℝ} {F G : ℝ → ℂ}
    (hβ : 0 < β) (hβ₁ : β < 1)
    (hF : AngularBetaValueBounds β x capF pathF F) (hG : AngularBetaValueBounds β x capG pathG G) :
    angularBetaOperator β (fun v => F v-G v) x = angularBetaOperator β F x-angularBetaOperator β G x := by
  let K := angularBetaValueKernel β (fun v => F v-G v) x
  let A := angularBetaValueKernel β F x
  let B := angularBetaValueKernel β G x
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  have hA : Integrable A (ν.prod ν) := integrable_angularBetaValueKernel hβ hβ₁ hF
  have hB : Integrable B (ν.prod ν) := integrable_angularBetaValueKernel hβ hβ₁ hG
  have hEq : K = fun p => A p-B p := by
    funext p
    unfold K A B
    simp only [angularBetaValueKernel,angularBetaCompensation,smul_sub]
    abel
  have hI : Integrable K (ν.prod ν) := hEq.symm ▸ hA.sub hB
  rw [angularBetaOperator_eq_productIntegral hI,angularBetaOperator_eq_productIntegral hA,
    angularBetaOperator_eq_productIntegral hB]
  change ((Real.Gamma β : ℂ)^2)⁻¹ * (∫ vl, K vl ∂ν.prod ν) = _
  rw [hEq,integral_sub hA hB,mul_sub]

/-- The absolute value of the normalized beta operator is bounded by its
integrable compensation envelope. -/
theorem norm_angularBetaOperator_le_of_valueBounds {β x cap path : ℝ} {K : ℝ → ℂ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hK : AngularBetaValueBounds β x cap path K) :
    ‖angularBetaOperator β K x‖ ≤ ‖((Real.Gamma β : ℂ)^2)⁻¹‖ *
      ((path+cap*(∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v))*
        (∫ l in Ioo (0:ℝ) 1, angularBetaWeight (1-β) β l)) := by
  let F := angularBetaValueKernel β K x
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  have hF : Integrable F (ν.prod ν) := integrable_angularBetaValueKernel hβ hβ₁ hK
  rw [angularBetaOperator_eq_integral_swap hβ hβ₁ hK,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖∫ l, ∫ v, F (v,l) ∂ν ∂ν‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI := integrable_angularBetaValueEnvelope hβ hβ₁ cap path
  refine (integral_mono_ae hF.integral_prod_right.norm hI ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact (norm_integral_le_integral_norm _).trans
      (integral_norm_angularBetaValueKernel_slice_le hβ hβ₁ hK hl)
  · unfold angularBetaValueEnvelope
    rw [integral_const_mul]

/-- Compensated beta values with a common cap and path estimate pass through
pointwise convergence, preserving the nested integral in the source. -/
theorem tendsto_angularBetaOperator_of_valueBounds {ι : Type*} {f : Filter ι} [f.IsCountablyGenerated]
    {β x cap path : ℝ} {G : ι → ℝ → ℂ} {K : ℝ → ℂ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hK : AngularBetaValueBounds β x cap path K)
    (hG : ∀ᶠ i in f, AngularBetaValueBounds β x cap path (G i))
    (hT : ∀ v, Tendsto (fun i => G i v) f (𝓝 (K v))) :
    Tendsto (fun i => angularBetaOperator β (G i) x) f (𝓝 (angularBetaOperator β K x)) := by
  let ν := volume.restrict (Ioo (0:ℝ) 1)
  let H (i : ι) := angularBetaValueKernel β (G i) x
  let J := angularBetaValueKernel β K x
  have hMeas : ∀ᶠ i in f, StronglyMeasurable (H i) := hG.mono fun _ hi =>
    (measurable_angularBetaValueKernel hi.measurable).stronglyMeasurable
  have hInner {l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun i => ∫ v, H i (v,l) ∂ν) f (𝓝 (∫ v, J (v,l) ∂ν)) := by
    let L := angularBetaLambdaWeight β l
    let B := angularBetaWeight β β
    have hL : 0 ≤ L := angularBetaLambdaWeight_nonneg hl
    apply tendsto_integral_filter_of_dominated_convergence (fun v => B v*(L*(2*cap)))
    · exact hMeas.mono fun _ hi => (hi.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    · filter_upwards [hG] with i hi
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hB : 0 ≤ B v := angularBetaWeight_nonneg hv
      change ‖B v • (L • angularBetaCompensation β (G i) x v l)‖ ≤ _
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hB,Real.norm_of_nonneg hL]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_angularBetaCompensation_le hβ hi hl v) hL) hB
    · exact (integrableOn_angularBetaWeight hβ hβ).mul_const _
    · exact ae_of_all _ fun v => by
        change Tendsto (fun i => B v • (L • (G i v-((1-l)^β : ℝ) • G i (angularBetaArgument x v l)))) f
          (𝓝 (B v • (L • (K v-((1-l)^β : ℝ) • K (angularBetaArgument x v l)))))
        exact ((hT v).sub ((hT (angularBetaArgument x v l)).const_smul _)).const_smul L |>.const_smul (B v)
  have hOuter : Tendsto (fun i => ∫ l, ∫ v, H i (v,l) ∂ν ∂ν) f (𝓝 (∫ l, ∫ v, J (v,l) ∂ν ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (angularBetaValueEnvelope β cap path)
    · exact hMeas.mono fun _ hi => (hi.prod_swap.integral_prod_right' (ν := ν)).aestronglyMeasurable
    · filter_upwards [hG] with i hi
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact (norm_integral_le_integral_norm _).trans (integral_norm_angularBetaValueKernel_slice_le hβ hβ₁ hi hl)
    · exact integrable_angularBetaValueEnvelope hβ hβ₁ cap path
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact hInner hl
  rw [angularBetaOperator_eq_integral_swap hβ hβ₁ hK]
  exact (hOuter.const_mul _).congr' (hG.mono fun _ hi => (angularBetaOperator_eq_integral_swap hβ hβ₁ hi).symm)

end LevyProbe
