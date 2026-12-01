module

public import Limiting.AngularOperatorCompletion
public import Limiting.AngularNormalizedOperator
public import Limiting.AngularBetaPathBound
public import Limiting.AngularBetaValue
public import Limiting.DampedMomentLinearRegularity
public import Limiting.MomentTransformBounds

/-! Exact scalar value continuity of the polar operator on the positive weighted graph. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

private theorem integrate_nonneg_betaWeight (β : ℝ) :
    0 ≤ ∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v :=
  setIntegral_nonneg measurableSet_Ioo fun _ hv => angularBetaWeight_nonneg hv

private theorem integrableOn_betaWeight_mul_norm_sub_of_le {β cap x l : ℝ} {K : ℝ → ℂ}
    (hβ : 0 < β) (hK : Measurable K) (hCap : ∀ v, ‖K v‖ ≤ cap) :
    IntegrableOn (fun v => angularBetaWeight β β v*‖K v-K (angularBetaArgument x v l)‖) (Ioo (0:ℝ) 1) := by
  have hV : Measurable (fun v => angularBetaArgument x v l) := by unfold angularBetaArgument; fun_prop
  have hM := (measurable_angularBetaWeight β β).mul (hK.sub (hK.comp hV)).norm
  refine ((integrableOn_angularBetaWeight hβ hβ).mul_const (2*cap)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have hW : 0 ≤ angularBetaWeight β β v := angularBetaWeight_nonneg hv
  rw [Real.norm_of_nonneg (mul_nonneg hW (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    ((add_le_add (hCap _) (hCap _)).trans_eq (by ring))) hW

private theorem norm_angularPairing_normalized_sub_le (h : ℂ) (v y : ℝ) :
    ‖angularPairing h (normalizedAngularDirection v)-angularPairing h (normalizedAngularDirection y)‖ ≤ 2*‖h‖*|v-y| := by
  have hEq : angularPairing h (normalizedAngularDirection v)-angularPairing h (normalizedAngularDirection y) =
      (((2*(v-y)*h.im : ℝ)) : ℂ)*Complex.I := by
    apply Complex.ext
    · simp [re_angularPairing_normalizedAngularDirection,Complex.mul_re]
    · rw [angularPairing_normalizedAngularDirection,angularPairing_normalizedAngularDirection]
      simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,Complex.I_re,
        Complex.ofReal_re,mul_one,mul_zero,add_zero,zero_add]
      ring
  rw [hEq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg zero_le_two]
  have h := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm h) (mul_nonneg zero_le_two (abs_nonneg (v-y)))
  exact h.trans_eq (by ring)

private theorem radialIntegral_nonneg (β d q : ℝ) : 0 ≤ ∫ t in Ioi (0:ℝ), t^q*Real.exp (-(d*t^β)) :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _)

private theorem norm_angularNormalizedRadial_sub_le {β d : ℝ}
    (hβ : 0 < β) (hd : 0 < d) (h : ℂ) (hh : 0 ≤ h.re)
    (F : AngularProfilePair) (hF : ∀ a : AngularSegment, d ≤ (F.1 a).re) (v y : ℝ) :
    ‖angularNormalizedRadial β h F v-angularNormalizedRadial β h F y‖ ≤
      (2*‖h‖*(β*∫ t in Ioi (0:ℝ), t^β*Real.exp (-(d*t^β))))*|v-y| +
      (β*∫ t in Ioi (0:ℝ), t^(β+β-1)*Real.exp (-(d*t^β)))*
        ‖F.1 (clampAngularSegment v)-F.1 (clampAngularSegment y)‖ := by
  let A (v : ℝ) := angularPairing h (normalizedAngularDirection v)
  let B (v : ℝ) := F.1 (clampAngularSegment v)
  let R (h a : ℂ) := dampedMomentIntegral β β h a
  let C₁ := ∫ t in Ioi (0:ℝ), t^β*Real.exp (-(d*t^β))
  let C₂ := ∫ t in Ioi (0:ℝ), t^(β+β-1)*Real.exp (-(d*t^β))
  have hA (v : ℝ) : 0 ≤ (A v).re := by simpa only [A,re_angularPairing_normalizedAngularDirection] using hh
  have h₁ : ‖R (A v) (B v)-R (A y) (B v)‖ ≤ C₁*‖A v-A y‖ :=
    norm_dampedMomentIntegral_sub_linear_le hβ hβ hd (hA v) (hA y) (hF _)
  have h₂ : ‖R (A y) (B v)-R (A y) (B y)‖ ≤ C₂*‖B v-B y‖ :=
    norm_dampedMomentIntegral_sub_le hβ hβ hd (hA y) (hF _) (hF _)
  have hSub : ‖R (A v) (B v)-R (A y) (B y)‖ ≤ C₁*(2*‖h‖*|v-y|)+C₂*‖B v-B y‖ := by
    have hTri : ‖R (A v) (B v)-R (A y) (B y)‖ ≤
        ‖R (A v) (B v)-R (A y) (B v)‖+‖R (A y) (B v)-R (A y) (B y)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (R (A v) (B v)) (R (A y) (B v)) (R (A y) (B y))
    exact hTri.trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left
      (norm_angularPairing_normalized_sub_le h v y) (radialIntegral_nonneg _ _ _))) h₂)
  change ‖(β:ℂ)*R (A v) (B v)-(β:ℂ)*R (A y) (B y)‖ ≤ _
  rw [← mul_sub,norm_mul,Complex.norm_of_nonneg hβ.le]
  exact (mul_le_mul_of_nonneg_left hSub hβ.le).trans_eq (by ring)

private theorem measurable_angularNormalizedRadial (β : ℝ) (h : ℂ) (F : AngularProfilePair) :
    Measurable (angularNormalizedRadial β h F) := by
  have hA := (continuous_angularPairing_normalizedAngularDirection h).measurable
  have hB : Measurable (fun v : ℝ => F.1 (clampAngularSegment v)) :=
    (F.1.continuous.comp continuous_clampAngularSegment).measurable
  unfold angularNormalizedRadial angularRadialLayer
  exact ((measurable_dampedMomentIntegral β β).comp (hA.prodMk hB)).const_mul _

private theorem norm_angularNormalizedRadial_le {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (h : ℂ) (hh : 0 ≤ h.re) (F : AngularProfilePair) (hF : ∀ a : AngularSegment, d ≤ (F.1 a).re)
    (v : ℝ) : ‖angularNormalizedRadial β h F v‖ ≤ β*∫ t in Ioi (0:ℝ), t^(β-1)*Real.exp (-(d*t^β)) := by
  have hR : 0 ≤ (angularPairing h (normalizedAngularDirection v)).re := by
    rwa [re_angularPairing_normalizedAngularDirection]
  unfold angularNormalizedRadial angularRadialLayer
  rw [norm_mul,Complex.norm_of_nonneg hβ.le]
  exact mul_le_mul_of_nonneg_left (norm_dampedMomentIntegral_le_fractional hβ hβ hd hR (hF _)) hβ.le

private theorem norm_angularNormalizedRadial_profile_sub_le {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (h : ℂ) (hh : 0 ≤ h.re) (F G : AngularProfilePair)
    (hF : ∀ a : AngularSegment, d ≤ (F.1 a).re) (hG : ∀ a : AngularSegment, d ≤ (G.1 a).re)
    (v : ℝ) : ‖angularNormalizedRadial β h F v-angularNormalizedRadial β h G v‖ ≤
      (β*∫ t in Ioi (0:ℝ), t^(β+β-1)*Real.exp (-(d*t^β)))*‖F-G‖ := by
  let a := clampAngularSegment v
  let A := angularPairing h (normalizedAngularDirection v)
  have hR : 0 ≤ A.re := by rwa [re_angularPairing_normalizedAngularDirection]
  have hV : ‖F.1 a-G.1 a‖ ≤ ‖F-G‖ := ((F-G).1.norm_coe_le_norm a).trans (le_max_left _ _)
  unfold angularNormalizedRadial angularRadialLayer
  rw [← mul_sub,norm_mul,Complex.norm_of_nonneg hβ.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_dampedMomentIntegral_sub_le hβ hβ hd hR (hF a) (hG a)).trans
    (mul_le_mul_of_nonneg_left hV (radialIntegral_nonneg _ _ _))) hβ.le

private theorem exists_angularNormalizedRadial_valueBounds {β r d M : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (hd : 0 < d) (hM : 0 ≤ M)
    (h : ℂ) (hh : 0 ≤ h.re) :
    ∃ cap path : ℝ, ∀ x : ℝ, x ∈ Icc 0 1 → ∀ F : AngularProfilePair, F ∈ angularWeightedGraphSpace hr₁ → ‖F‖ ≤ M →
      (∀ a : AngularSegment, d ≤ (F.1 a).re) →
      AngularBetaValueBounds β x cap path (angularNormalizedRadial β h F) := by
  let cap := β*∫ t in Ioi (0:ℝ), t^(β-1)*Real.exp (-(d*t^β))
  let A := 2*‖h‖*(β*∫ t in Ioi (0:ℝ), t^β*Real.exp (-(d*t^β)))
  let B := β*∫ t in Ioi (0:ℝ), t^(β+β-1)*Real.exp (-(d*t^β))
  let W := angularBetaWeight β β
  let m := ∫ v in Ioo (0:ℝ) 1, W v
  let P := angularBetaPathCap β r
  have hcap : 0 ≤ cap := mul_nonneg hβ.le (radialIntegral_nonneg _ _ _)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
    (mul_nonneg hβ.le (radialIntegral_nonneg _ _ _))
  have hB : 0 ≤ B := mul_nonneg hβ.le (radialIntegral_nonneg _ _ _)
  have hm : 0 ≤ m := integrate_nonneg_betaWeight β
  have hP : 0 ≤ P := angularBetaPathCap_nonneg hr₁
  let path := A*m+B*M*P+8*cap*m
  refine ⟨cap,path,fun x hx F hF hFM hFP => ?_⟩
  let K := angularNormalizedRadial β h F
  let V (v : ℝ) := F.1 (clampAngularSegment v)
  have hKM : Measurable K := measurable_angularNormalizedRadial β h F
  have hKC v : ‖K v‖ ≤ cap := norm_angularNormalizedRadial_le hβ hd h hh F hFP v
  have hVM : Measurable V := (F.1.continuous.comp continuous_clampAngularSegment).measurable
  have hVC v : ‖V v‖ ≤ ‖F‖ := (F.1.norm_coe_le_norm _).trans (le_max_left _ _)
  have hWI : IntegrableOn W (Ioo (0:ℝ) 1) := integrableOn_angularBetaWeight hβ hβ
  refine ⟨hKM,hKC,fun l hl => ?_⟩
  let Y (v : ℝ) := angularBetaArgument x v l
  have hKI := integrableOn_betaWeight_mul_norm_sub_of_le (x := x) (l := l) hβ hKM hKC
  by_cases hLS : l ≤ 1/4
  · have hVI := integrableOn_betaWeight_mul_norm_sub_of_le (x := x) (l := l) hβ hVM hVC
    have hBound : ∀ᵐ v ∂volume.restrict (Ioo (0:ℝ) 1), W v*‖K v-K (Y v)‖ ≤
        (A*l)*W v+B*(W v*‖V v-V (Y v)‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hDist : |v-Y v| ≤ l := by
        have hEq : v-Y v = l*(v+x-1) := by unfold Y angularBetaArgument; ring
        rw [hEq,abs_mul,abs_of_nonneg hl.1.le]
        have hX : |v+x-1| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1,hx.1],by linarith [hv.2,hx.2]⟩
        exact mul_le_of_le_one_right hl.1.le hX
      have h := norm_angularNormalizedRadial_sub_le hβ hd h hh F hFP v (Y v)
      have h' : ‖K v-K (Y v)‖ ≤ A*l+B*‖V v-V (Y v)‖ :=
        h.trans (add_le_add (mul_le_mul_of_nonneg_left hDist hA) le_rfl)
      exact (mul_le_mul_of_nonneg_left h' (angularBetaWeight_nonneg hv)).trans_eq (by ring)
    calc
      _ ≤ ∫ v in Ioo (0:ℝ) 1, (A*l)*W v+B*(W v*‖V v-V (Y v)‖) :=
        integral_mono_ae hKI ((hWI.const_mul _).add (hVI.const_mul _)) hBound
      _ = (A*l)*m+B*(∫ v in Ioo (0:ℝ) 1, W v*‖V v-V (Y v)‖) := by
        rw [integral_add (hWI.const_mul _) (hVI.const_mul _),integral_const_mul,integral_const_mul]
      _ ≤ (A*l)*m+B*(‖F‖*(P*l)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (integral_betaWeight_mul_norm_profile_sub_le hβ hβ₁ hr hr₁ F hF hx ⟨hl.1.le,hLS⟩) hB)
      _ = (A*m+B*‖F‖*P)*l := by ring
      _ ≤ (A*m+B*M*P)*l := by
        gcongr
        exact hl.1.le
      _ ≤ _ := by dsimp only [path]; nlinarith [mul_nonneg (mul_nonneg hcap hm) hl.1.le]
  · have hBound : ∀ᵐ v ∂volume.restrict (Ioo (0:ℝ) 1), W v*‖K v-K (Y v)‖ ≤ (2*cap)*W v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      rw [mul_comm (2*cap)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        ((add_le_add (hKC _) (hKC _)).trans_eq (by ring))) (angularBetaWeight_nonneg hv)
    calc
      _ ≤ ∫ v in Ioo (0:ℝ) 1, (2*cap)*W v := integral_mono_ae hKI (hWI.const_mul _) hBound
      _ = (2*cap)*m := integral_const_mul _ _
      _ ≤ 8*cap*m*l := by
        have h := mul_le_mul_of_nonneg_left (show (1/4:ℝ) ≤ l from le_of_lt (lt_of_not_ge hLS))
          (show 0 ≤ 8*cap*m from by positivity)
        linarith
      _ ≤ _ := by dsimp only [path]; nlinarith [mul_nonneg (mul_nonneg hA hm) hl.1.le,
        mul_nonneg (mul_nonneg (mul_nonneg hB hM) hP) hl.1.le]

/-- A common bound for all normalized angles and all bounded positive graph
profiles at the given spectral parameter. -/
theorem exists_angularUpsilonValue_bound {β r d M : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1) (hd : 0 < d) (hM : 0 ≤ M)
    {z : ℂ} (hz : 0 ≤ z.im) :
    ∃ C : ℝ, ∀ F : AngularProfilePair, F ∈ angularWeightedGraphSpace hr₁ → ‖F‖ ≤ M →
      (∀ a : AngularSegment, d ≤ (F.1 a).re) → ∀ a : AngularSegment,
      ‖angularUpsilonTransform β z (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a)‖ ≤ C := by
  let h := -Complex.I*z
  have hh : 0 ≤ h.re := by simpa only [h,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using hz
  obtain ⟨cap,path,hB⟩ := exists_angularNormalizedRadial_valueBounds hβ hβ₁ hr hr₁ hd hM h hh
  refine ⟨‖((Real.Gamma β : ℂ)^2)⁻¹‖ *
    ((path+cap*(∫ v in Ioo (0:ℝ) 1, angularBetaWeight β β v))*
      (∫ l in Ioo (0:ℝ) 1, angularBetaWeight (1-β) β l)),fun F hF hFM hFP a => ?_⟩
  rw [angularUpsilonTransform_eq_angularBetaOperator hβ hz F (fun b => hd.trans_le (hFP b)) a.property]
  exact norm_angularBetaOperator_le_of_valueBounds hβ hβ₁ (hB (a:ℝ) a.property F hF hFM hFP)

/-- Exact scalar value continuity for the polar angular integral, in the
source's weighted graph norm. This needs no derivative smoothing of the output. -/
theorem continuousOn_angularUpsilonValue {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) {z : ℂ} (hz : 0 ≤ z.im) (x : AngularSegment) :
    ContinuousOn (fun F => angularUpsilonTransform β z
      (angularProfileHomogeneousExtension β F) (normalizedAngularDirection x)) (positiveAngularGraph hr₁) := by
  intro F hF
  let A := positiveAngularGraph hr₁
  let h := -Complex.I*z
  let K (F : AngularProfilePair) := angularNormalizedRadial β h F
  have hh : 0 ≤ h.re := by simpa only [h,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using hz
  obtain ⟨m,hm₀,hm⟩ := exists_segment_realFloor F hF.2
  let d := m/2
  have hd : 0 < d := half_pos hm₀
  let M := ‖F‖+1
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) zero_le_one
  obtain ⟨cap,path,hB⟩ := exists_angularNormalizedRadial_valueBounds hβ hβ₁ hr hr₁ hd hM h hh
  have hId : Tendsto (id : AngularProfilePair → AngularProfilePair) (𝓝[A] F) (𝓝 F) := by
    simpa only [tendsto_id'] using (nhdsWithin_le_nhds : 𝓝[A] F ≤ 𝓝 F)
  have hN : ∀ᶠ G in 𝓝[A] F, ‖G‖ ≤ M ∧ ∀ a : AngularSegment, d ≤ (G.1 a).re := by
    have hD := Metric.tendsto_nhds.1 hId (min d 1) (lt_min hd zero_lt_one)
    filter_upwards [hD] with G hG
    have hNear : ‖G-F‖ < min d 1 := by simpa only [dist_eq_norm,id_eq] using hG
    have hNorm : ‖G‖ ≤ M := by
      have hTri := norm_add_le (G-F) F
      rw [sub_add_cancel] at hTri
      have hS := hNear.trans_le (min_le_right _ _)
      dsimp only [M]
      linarith
    refine ⟨hNorm,fun a => ?_⟩
    have hVal : ‖(F-G).1 a‖ ≤ ‖F-G‖ := ((F-G).1.norm_coe_le_norm a).trans (le_max_left _ _)
    have h := (Complex.re_le_norm ((F-G).1 a)).trans hVal
    change (F.1 a).re-(G.1 a).re ≤ _ at h
    rw [norm_sub_rev] at h
    have hm' := hm a
    have hS := hNear.trans_le (min_le_left _ _)
    dsimp only [d] at hS ⊢
    linarith
  have hFP (a : AngularSegment) : d ≤ (F.1 a).re := by
    have h := hm a
    exact (show d ≤ m by dsimp only [d]; linarith [hd]).trans h
  have hFK : ‖F‖ ≤ M := le_add_of_nonneg_right zero_le_one
  have hGF : ∀ᶠ G in 𝓝[A] F, AngularBetaValueBounds β (x:ℝ) cap path (K G) := by
    filter_upwards [hN,self_mem_nhdsWithin] with G hG hD
    exact hB (x:ℝ) x.property G hD.1 hG.1 hG.2
  have hP (v : ℝ) : Tendsto (fun G => K G v) (𝓝[A] F) (𝓝 (K F v)) := by
    let L := β*∫ t in Ioi (0:ℝ), t^(β+β-1)*Real.exp (-(d*t^β))
    have hL : 0 ≤ L := mul_nonneg hβ.le (radialIntegral_nonneg _ _ _)
    have hL₁ : 0 < L+1 := add_pos_of_nonneg_of_pos hL zero_lt_one
    apply Metric.tendsto_nhds.2
    intro e he
    have hD := Metric.tendsto_nhds.1 hId (e/(L+1)) (div_pos he hL₁)
    filter_upwards [hN,hD] with G hG hNear
    have hδ : ‖G-F‖ < e/(L+1) := by simpa only [dist_eq_norm,id_eq] using hNear
    rw [dist_eq_norm]
    calc
      _ ≤ L*‖G-F‖ := norm_angularNormalizedRadial_profile_sub_le hβ hd h hh G F hG.2 hFP v
      _ ≤ (L+1)*‖G-F‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < e := by
        have hEq : (L+1)*(e/(L+1)) = e := by field_simp [hL₁.ne']
        rw [← hEq]
        exact mul_lt_mul_of_pos_left hδ hL₁
  have hT := tendsto_angularBetaOperator_of_valueBounds hβ hβ₁ (hB (x:ℝ) x.property F hF.1 hFK hFP) hGF hP
  change Tendsto _ (𝓝[A] F) (𝓝 (angularUpsilonTransform β z _ _))
  rw [angularUpsilonTransform_eq_angularBetaOperator hβ hz F hF.2 x.property]
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with G hG
  exact (angularUpsilonTransform_eq_angularBetaOperator hβ hz G hG.2 x.property).symm

/-- The completed operator needs only the smooth graph realization and its
weighted Lipschitz estimate. Scalar value continuity is supplied by the beta formula. -/
theorem weightedAngularUpsilon_of_smooth {β r : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hr : 0 < r) (hr₁ : r < 1)
    {S : ℂ → AngularProfilePair → AngularProfilePair} (hL : SmoothPositiveAngularLipschitz hr S)
    (hS : ∀ z : ℂ, 0 < z.im → ∀ F : AngularProfilePair,
      F ∈ angularC1Pairs hr → (∀ a : AngularSegment, 0 < (F.1 a).re) →
      S z F ∈ angularWeightedGraphSpace hr₁ ∧ ∀ a : AngularSegment,
      angularProfileValueEval a (S z F) = angularUpsilonTransform β z
        (angularProfileHomogeneousExtension β F) (normalizedAngularDirection a)) :
    IsWeightedAngularUpsilon β hr₁ (completeSmoothAngularOperator hr hr₁ S) ∧
      ∀ ε : ℝ, UniformPositiveAngularLipschitz hr₁ ε (completeSmoothAngularOperator hr hr₁ S) :=
  ⟨isWeightedAngularUpsilon_completeSmoothAngularOperator hr hr₁ hL hS
      (fun _ hz => continuousOn_angularUpsilonValue hβ hβ₁ hr hr₁ hz.le),
    uniformPositiveAngularLipschitz_completeSmoothAngularOperator hr hr₁ hL⟩

end LevyProbe
