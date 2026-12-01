module

public import EntryLaw.SmallAlphaFixedHeightProfile
public import EntryLaw.SmallAlphaApproximateFixedPointExact
public import Limiting.AngularZeroSeed
public import Limiting.BoundaryContinuity

/-! Identify the constant angular fixed point along the positive imaginary axis. -/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace LevyProbe

private theorem negI_mul_imaginary (η : ℝ) : -Complex.I*((η:ℂ)*Complex.I) = (η:ℂ) := by
  calc
    _ = -(η:ℂ)*(Complex.I*Complex.I) := by ring
    _ = _ := by simp [Complex.I_mul_I]

private theorem angularNormalizedRadial_const_imaginary (β η : ℝ) (c : ℂ) :
    angularNormalizedRadial β (-Complex.I*((η:ℂ)*Complex.I)) (angularConstantProfile c) =
      fun _ => angularRadialLayer β c (η:ℂ) := by
  funext x
  unfold angularNormalizedRadial
  rw [negI_mul_imaginary,angularPairing_normalizedAngularDirection]
  change angularRadialLayer β c _ = _
  simp

private theorem angularBetaOperator_one {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (x : AngularSegment) :
    angularBetaOperator β (fun _ => 1) x = (angularZeroSeedValue β:ℂ)^2 := by
  let q := angularZeroSeedValue β
  let F := angularConstantProfile (q:ℂ)
  have hq : 0 < q := angularZeroSeedValue_pos hβ hβ₁
  have hc : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hF (a : AngularSegment) : 0 < (F.1 a).re := by
    change 0 < ((q:ℂ).re)
    simpa only [Complex.ofReal_re] using hq
  let u := normalizedAngularDirection x
  have hu : 0 ≤ u.re := x.property.1
  have hu' : 0 ≤ u.im := sub_nonneg.mpr x.property.2
  have hSum : u.re+u.im = 1 := by change (x:ℝ)+(1-(x:ℝ)) = 1; ring
  have hU := angularUpsilonTransform_eq_angularBetaOperator (z := (0:ℂ))
    hβ (by simp) F hF x.property
  have hIdent : angularUpsilonTransform β 0 (angularProfileHomogeneousExtension β F) u =
      angularUpsilonTransform β 0 (angularZeroSeed β) u := by
    apply angularUpsilonTransform_congr_firstQuadrant hu hu'
    intro v hRe hIm
    have hv : 0 ≤ v.re ∧ 0 ≤ v.im ∧ 0 < v.re+v.im := ⟨hRe.le,hIm.le,add_pos hRe hIm⟩
    rw [angularProfileHomogeneousExtension,ite_eq_left hv,angularZeroSeed]
    change (((v.re+v.im)^β:ℝ):ℂ)*(q:ℂ) = _
    rw [mul_comm]
  change angularUpsilonTransform β 0 (angularProfileHomogeneousExtension β F) u = _ at hU
  rw [hIdent,angularUpsilonTransform_angularZeroSeed hβ hβ₁ hu hu'
    (by rw [hSum]; exact zero_lt_one),angularZeroSeed,hSum,Real.one_rpow,Complex.ofReal_one,mul_one] at hU
  have hA : 0 < ((q:ℂ)).re := by simpa only [Complex.ofReal_re] using hq
  have hK : angularNormalizedRadial β (-Complex.I*(0:ℂ)) F = fun _ => (q:ℂ)⁻¹ := by
    simpa only [F,Complex.ofReal_zero,zero_mul,angularRadialLayer_zero hβ hA] using
      angularNormalizedRadial_const_imaginary β 0 (q:ℂ)
  have hScale := angularBetaOperator_scale β (fun _ => 1) (q:ℂ)⁻¹ (x:ℝ)
  simp only [mul_one] at hScale
  rw [hK,hScale] at hU
  calc
    _ = (q:ℂ)*((q:ℂ)⁻¹*angularBetaOperator β (fun _ => 1) x) := by
      rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]
    _ = (q:ℂ)*(q:ℂ) := congrArg (fun w : ℂ => (q:ℂ)*w) hU.symm
    _ = _ := (pow_two _).symm

/-- The full angular transform is scalar on a constant input at imaginary
spectral parameter, including at zero height. -/
theorem angularUpsilonTransform_constant_imaginary {β η : ℝ} {c : ℂ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hη : 0 ≤ η) (hc : 0 < c.re) (x : AngularSegment) :
    angularUpsilonTransform β ((η:ℂ)*Complex.I)
        (angularProfileHomogeneousExtension β (angularConstantProfile c)) (normalizedAngularDirection x) =
      (Real.Gamma (1-β):ℂ)*scalarMomentTransform β β ((η:ℂ)*Complex.I) c := by
  have hz : 0 ≤ ((η:ℂ)*Complex.I).im := by simpa [Complex.mul_im] using hη
  have hF (a : AngularSegment) : 0 < ((angularConstantProfile c).1 a).re := hc
  rw [angularUpsilonTransform_eq_angularBetaOperator hβ hz _ hF x.property,
    angularNormalizedRadial_const_imaginary]
  have hScale := angularBetaOperator_scale β (fun _ => 1) (angularRadialLayer β c (η:ℂ)) (x:ℝ)
  simp only [mul_one] at hScale
  rw [hScale,angularBetaOperator_one hβ hβ₁ x,angularRadialLayer,scalarMomentTransform,negI_mul_imaginary]
  have hQ : (angularZeroSeedValue β:ℂ)^2 = (Real.Gamma (1-β):ℂ)/((β:ℂ)*(Real.Gamma β:ℂ)) := by
    rw [← Complex.ofReal_pow]
    have hG := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
    have hD := mul_pos hβ (Real.Gamma_pos_of_pos hβ)
    rw [angularZeroSeedValue,Real.sq_sqrt (div_nonneg hG.le hD.le),Complex.ofReal_div,Complex.ofReal_mul]
  have hb : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hG : (Real.Gamma β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hβ).ne'
  rw [hQ]
  field_simp

private theorem angularConstantProfile_mem_graph {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (c : ℂ) :
    angularConstantProfile c ∈ angularWeightedGraphSpace hr₁ := by
  let f : ℝ → ℂ := fun _ => c
  let d : ℝ → ℂ := fun _ => 0
  have hf : Continuous f := continuous_const
  have hd : Continuous d := continuous_const
  have h (a : ℝ) : HasDerivAt f (d a) a := hasDerivAt_const a c
  have hGraph := angularC1Pair_mem_graph hr hr₁ hf hd h
  have hEq : angularConstantProfile c = angularC1Pair hr hf hd := by
    apply Prod.ext
    · ext x
      rfl
    · ext x
      change 0 = (((angularCenterWeight (x:ℝ)^r:ℝ):ℂ) * 0)
      rw [mul_zero]
  exact hEq.symm ▸ hGraph

/-- The scalar physical fixed point gives a constant angular fixed point
for the exact weighted transform at every positive imaginary parameter. -/
theorem sourceWeightedUpsilon_fixedPoint_imaginary {α s η : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (hη : 0 < η) :
    let z := (η:ℂ)*Complex.I
    let F := angularConstantProfile ((Real.Gamma (1-α/2):ℂ)*fixedPoint α z)
    sourceWeightedUpsilon hα hs z F = F := by
  intro z F
  let β := α/2
  let y := fixedPoint α z
  let Γ := Real.Gamma (1-β)
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hY := fixedPoint_spec hα.1 hα.2 hz
  have hy : 0 < y.re := by
    have h := sectorInterior_phi hα.1 hα.2 hz hY.1
    rw [hY.2] at h
    exact h.1
  have hc : 0 < ((Γ:ℂ)*y).re := by rw [Complex.re_ofReal_mul]; exact mul_pos hΓ hy
  have hr : 0 < 1-α/2+s := by linarith [hα.2,hs.1]
  have hr₁ : 1-α/2+s < 1 := by linarith [hs.2]
  have hG : F ∈ angularWeightedGraphSpace hr₁ := angularConstantProfile_mem_graph hr hr₁ _
  obtain ⟨hUG,hV⟩ := (sourceWeightedUpsilon_spec hα hs).1 z hz F hG (fun _ => hc)
  apply AngularProfileCompatible.ext_value ((mem_angularWeightedGraphSpace_iff hr₁ _).1 hUG).1
    ((mem_angularWeightedGraphSpace_iff hr₁ _).1 hG).1
  ext a
  change angularProfileValueEval a (sourceWeightedUpsilon hα hs z F) = (Γ:ℂ)*y
  rw [hV]
  change angularUpsilonTransform β ((η:ℂ)*Complex.I) (angularProfileHomogeneousExtension β
    (angularConstantProfile ((Γ:ℂ)*y))) (normalizedAngularDirection a) = _
  rw [angularUpsilonTransform_constant_imaginary hβ hβ₁ hη.le hc]
  congr 1
  rw [scalarMomentTransform_eq_laplaceMoment hβ₁]
  have hCancel : ((Γ:ℂ)*y)/(Γ:ℂ) = y := by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΓ.ne'),one_mul]
  change (Real.Gamma β:ℂ)⁻¹ * laplaceMoment β (β-1) z (((Γ:ℂ)*y)/(Γ:ℂ)) = y
  rw [hCancel,mul_comm,← div_eq_mul_inv,← phi_eq_laplaceMoment,hY.2]

/-- The constant positive-height fixed points converge in the weighted
space to the explicit zero-height angular seed. -/
theorem tendsto_constantFixedPoint_imaginary_zero {α : ℝ} (hα : α ∈ Ioo 0 2) :
    Tendsto (fun η : ℝ => angularConstantProfile ((Real.Gamma (1-α/2):ℂ)*
      fixedPoint α ((η:ℂ)*Complex.I))) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (angularConstantProfile (angularZeroSeedValue (α/2):ℂ))) := by
  let β := α/2
  let q := angularZeroSeedValue β
  let Γ := Real.Gamma (1-β)
  let y : ℂ := (q/Γ:ℝ)
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  have hq : 0 < q := angularZeroSeedValue_pos hβ hβ₁
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  have hY : 0 < (q/Γ) := div_pos hq hΓ
  have hYsec : sector β y := by
    apply sectorInterior_sector hβ.le hβ₁.le
    refine ⟨by simpa only [y,Complex.ofReal_re] using hY,?_⟩
    change |((q/Γ:ℝ):ℂ).arg| < _
    rw [Complex.arg_ofReal_of_nonneg hY.le,abs_zero]
    positivity
  have hYne : y ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hQ : (Γ:ℂ)*y = (q:ℂ) := by
    change (Γ:ℂ)*((q/Γ:ℝ):ℂ) = (q:ℂ)
    rw [← Complex.ofReal_mul,← mul_div_assoc,mul_div_cancel_left₀ _ hΓ.ne']
  let a : AngularSegment := ⟨1,zero_le_one,le_rfl⟩
  have hu : normalizedAngularDirection a = (1:ℂ) := by
    apply Complex.ext <;> simp [normalizedAngularDirection,a]
  have hU := angularUpsilonTransform_constant_imaginary (η := 0) (c := (q:ℂ)) hβ hβ₁
    (le_refl 0) (by simpa only [Complex.ofReal_re] using hq) a
  simp only [Complex.ofReal_zero,zero_mul,hu] at hU
  have hCong : angularUpsilonTransform β 0
      (angularProfileHomogeneousExtension β (angularConstantProfile (q:ℂ))) 1 =
      angularUpsilonTransform β 0 (angularZeroSeed β) 1 := by
    apply angularUpsilonTransform_congr_firstQuadrant (by simp) (by simp)
    intro v hRe hIm
    rw [angularProfileHomogeneousExtension,ite_eq_left (show 0 ≤ v.re ∧ 0 ≤ v.im ∧ 0 < v.re+v.im
      from ⟨hRe.le,hIm.le,add_pos hRe hIm⟩),angularZeroSeed]
    change (((v.re+v.im)^β:ℝ):ℂ)*(q:ℂ) = _
    rw [mul_comm]
  rw [hCong,angularUpsilonTransform_angularZeroSeed hβ hβ₁ (by simp) (by simp) (by simp)] at hU
  have hSeed : angularZeroSeed β 1 = (q:ℂ) := by simp [angularZeroSeed,q]
  rw [hSeed,← hQ,scalarMomentTransform_eq_laplaceMoment hβ₁] at hU
  have hCancel : ((Γ:ℂ)*y)/(Γ:ℂ) = y := by
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΓ.ne'),one_mul]
  rw [hCancel,mul_comm ((Real.Gamma β:ℂ)⁻¹),← div_eq_mul_inv,← phi_eq_laplaceMoment] at hU
  have hFix : phi α 0 y = y := (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hΓ.ne') hU).symm
  obtain ⟨w,hw,hwFix,hwT⟩ := fixedPoint_tendsto_real hα.1 hα.2 0
  have hwNe : w ≠ 0 := fun e => by simpa [e] using hw.1
  have hW : w = y := phi_sector_fixedPoint_real_unique hα.1 hα.2
    (sectorInterior_sector hβ.le hβ₁.le hw) hYsec hwNe hYne hwFix (by simpa only [Complex.ofReal_zero])
  subst w
  let z (η : ℝ) : ℂ := (η:ℂ)*Complex.I
  have hZ : Tendsto z (𝓝[Ioi (0:ℝ)] 0) (𝓝[{w : ℂ | 0 < w.im}] (0:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hCont : Continuous z := Complex.continuous_ofReal.mul continuous_const
      simpa only [z,Complex.ofReal_zero,zero_mul] using (hCont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)] with η hη
      simpa [z,Complex.mul_im] using hη
  have hT := ((show Tendsto (fixedPoint α) (𝓝[{w : ℂ | 0 < w.im}] (0:ℂ)) (𝓝 y) by
    simpa only [Complex.ofReal_zero] using hwT).comp hZ).const_mul (Γ:ℂ)
  rw [hQ] at hT
  exact angularConstantProfile.continuous.continuousAt.tendsto.comp hT

end LevyProbe
