module

public import EntryLaw.SmallAlphaFixedHeightScalar
public import Limiting.AngularProfileRegularity

/-! Reduce the weighted fixed-height seed to asymptotic reality of the rotated resolvent. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LevyProbe

/-- Embed a scalar as a constant angular value with zero derivative. -/
def angularConstantProfile : ℂ →L[ℂ] AngularProfilePair :=
  (show ℂ →ₗ[ℂ] AngularProfilePair from
    { toFun := fun c => (ContinuousMap.const _ c, 0)
      map_add' := by
        intro a b
        apply Prod.ext
        · ext x
          rfl
        · exact zero_add _ |>.symm
      map_smul' := by
        intro c z
        apply Prod.ext
        · ext x
          rfl
        · change (0 : C(AngularSegment,ℂ)) = c • 0
          ext a
          change (0:ℂ) = c*0
          exact (mul_zero c).symm }).mkContinuous 1 (by
      intro c
      rw [one_mul,Prod.norm_def,max_le_iff]
      refine ⟨(ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun _ => le_rfl),?_⟩
      change ‖(0 : C(AngularSegment,ℂ))‖ ≤ ‖c‖
      simpa only [norm_zero] using norm_nonneg c)

private def realAngularEndpoint : AngularSegment := ⟨1,zero_le_one,le_rfl⟩

@[simp] theorem angularProfileValueEval_angularConstantProfile (a : AngularSegment) (z : ℂ) :
    angularProfileValueEval a (angularConstantProfile z) = z := rfl

private def angularEndpointDifference : AngularProfilePair →L[ℂ] AngularProfilePair :=
  ContinuousLinearMap.id ℂ _ - angularConstantProfile.comp (angularProfileValueEval realAngularEndpoint)

private theorem norm_angularEndpointDifference_le (F : AngularProfilePair) :
    ‖angularEndpointDifference F‖ ≤ 2*‖F‖ := by
  have hC (z : ℂ) : ‖angularConstantProfile z‖ ≤ ‖z‖ := by
    change ‖((ContinuousMap.const AngularSegment z,0) : AngularProfilePair)‖ ≤ _
    rw [Prod.norm_def,max_le_iff]
    exact ⟨(ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun _ => le_rfl),
      by simpa only [norm_zero] using norm_nonneg z⟩
  have hE : ‖angularProfileValueEval realAngularEndpoint F‖ ≤ ‖F‖ :=
    (ContinuousMap.norm_coe_le_norm F.1 realAngularEndpoint).trans (le_max_left _ _)
  change ‖F - angularConstantProfile (angularProfileValueEval realAngularEndpoint F)‖ ≤ _
  calc
    _ ≤ ‖F‖ + ‖angularConstantProfile (angularProfileValueEval realAngularEndpoint F)‖ := norm_sub_le _ _
    _ ≤ ‖F‖ + ‖F‖ := add_le_add le_rfl ((hC _).trans hE)
    _ = _ := (two_mul _).symm

private theorem angularEndpointDifference_cavityAngularPower_ofReal {β s t : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) (ht : 0 ≤ t) :
    angularEndpointDifference (cavityAngularPower hβ hβ₁ hs ⟨(t:ℂ), by simpa only [Complex.ofReal_re]⟩) = 0 := by
  have hC : cavityAngularPower hβ hβ₁ hs ⟨(t:ℂ), by simpa only [Complex.ofReal_re]⟩ =
      angularConstantProfile ((t:ℂ)^(β:ℂ)) := by
    apply Prod.ext
    · ext a
      change angularPowerProfile β (t:ℂ) a = (t:ℂ)^(β:ℂ)
      rw [angularPowerProfile,angularPairing_normalizedAngularDirection]
      simp
    · ext a
      change angularWeightedPowerDerivative β (1-β+s) (t:ℂ) a = 0
      simp [angularWeightedPowerDerivative,angularPowerDerivative]
  rw [hC]
  change angularConstantProfile _ - angularConstantProfile (angularProfileValueEval realAngularEndpoint _) = _
  simp only [angularProfileValueEval_angularConstantProfile, sub_self]

private theorem norm_angularEndpointDifference_cavityAngularPower_le {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) {n : ℕ}
    (x : UpperEntries n) (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    let β := α/2
    ‖angularEndpointDifference (cavityAngularPower (half_pos hα.1) (by linarith [hα.2]) hs.1
      (rotatedDiagonalResolvent x j E η hη))‖ ≤
      2*(4+8*β)*(η⁻¹)^(β-s)*|(diagonalResolvent x j E η).re|^s := by
  let β := α/2
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  let R := diagonalResolvent x j E η
  let X := rotatedDiagonalResolvent x j E η hη
  have hI : 0 ≤ R.im := (diagonalResolvent_im_pos x j E η hη).le
  let Y : AngularHalfPlane := ⟨(R.im:ℂ), by simpa only [Complex.ofReal_re]⟩
  have hR : ‖R‖ ≤ η⁻¹ := by
    simpa only [one_div] using (norm_diagonalResolvent_le_inv x j E η hη)
  have hY : ‖(Y:ℂ)‖ ≤ η⁻¹ := by
    change ‖(R.im:ℂ)‖ ≤ _
    rw [Complex.norm_of_nonneg hI]
    exact (Complex.im_le_norm _).trans hR
  have hX : ‖(X:ℂ)‖ ≤ η⁻¹ := (norm_rotatedDiagonalResolvent x j E η hη).trans_le hR
  have hΔ : ‖(X:ℂ)-(Y:ℂ)‖ = |R.re| := by
    have h := show (X:ℂ)-(Y:ℂ) = -Complex.I*(R.re:ℂ) by
      change -Complex.I*R-(R.im:ℂ) = _
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [h,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hAbs : |R.re| ≤ η⁻¹ := by
    exact (Complex.abs_re_le_norm _).trans hR
  have hPow := Real.rpow_le_rpow (abs_nonneg _) hAbs (sub_nonneg.mpr hs.2.le)
  have hM := Real.rpow_le_rpow
    ((norm_nonneg (X:ℂ)).trans (le_max_left _ _)) (max_le hX hY) (sub_nonneg.mpr hs.2.le)
  let f := cavityAngularPower hβ hβ₁ hs.1 X
  let g := cavityAngularPower hβ hβ₁ hs.1 Y
  have hKill : angularEndpointDifference g = 0 :=
    angularEndpointDifference_cavityAngularPower_ofReal hβ hβ₁ hs.1 hI
  have hReg := norm_angularWeightedProfilePair_sub_le hβ hβ₁ hs.1 hs.2 X Y
  change ‖f-g‖ ≤ _ at hReg
  rw [hΔ] at hReg
  have hSplit : |R.re|^β = |R.re|^(β-s)*|R.re|^s := by
    rw [← Real.rpow_add' (abs_nonneg _) (by linarith [hβ] : β-s+s ≠ 0),sub_add_cancel]
  change ‖angularEndpointDifference f‖ ≤ 2*(4+8*β)*(η⁻¹)^(β-s)*|R.re|^s
  have hEq : angularEndpointDifference f = angularEndpointDifference (f-g) := by
    rw [map_sub,hKill,sub_zero]
  have hReg' : ‖f-g‖ ≤ 4*((η⁻¹)^(β-s)*|R.re|^s) + 8*β*(η⁻¹)^(β-s)*|R.re|^s := by
    refine hReg.trans (add_le_add ?_ ?_)
    · rw [hSplit]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (by positivity)) (by norm_num)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)
  calc
    _ = ‖angularEndpointDifference (f-g)‖ := congrArg norm hEq
    _ ≤ 2*‖f-g‖ := norm_angularEndpointDifference_le _
    _ ≤ 2*(4*((η⁻¹)^(β-s)*|R.re|^s) + 8*β*(η⁻¹)^(β-s)*|R.re|^s) :=
      mul_le_mul_of_nonneg_left hReg' (by norm_num)
    _ = _ := by ring

/-- At positive height the finite removal profile differs from its constant
endpoint by at most a fixed multiple of the corresponding real-resolvent moment. -/
theorem norm_smallAlphaGammaProfile_sub_constantEndpoint_le {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    let γ := smallAlphaGammaProfile hα hs.1 p law j E η hη
    ‖γ-angularConstantProfile ((Real.Gamma (1-α/2):ℂ)*removedFractionalDiagonalMoment p law j E η (α/2))‖ ≤
      (Real.Gamma (1-α/2)*2*(4+8*(α/2))*(η⁻¹)^(α/2-s))*
        ∫ x, |(diagonalResolvent x j E η).re|^s ∂removedLawAtCutoff p law n := by
  let β := α/2
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  let G := Real.Gamma (1-β)
  have hG : 0 < G := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  let P := removedLawAtCutoff p law n
  let f (x : UpperEntries n) := cavityAngularPower hβ hβ₁ hs.1 (rotatedDiagonalResolvent x j E η hη)
  let a (x : UpperEntries n) := |(diagonalResolvent x j E η).re|^s
  let K := 2*(4+8*β)*(η⁻¹)^(β-s)
  have hF : Integrable f P := integrable_cavityAngularPower_diagonal hβ hβ₁ hs.1 P j E η hη
  have hA : Integrable a P := by
    have hM : Measurable a :=
      (measurable_rpow_const s).comp
        (continuous_abs.comp (Complex.continuous_re.comp
          (continuous_resolventEntry j j E η hη.ne'))).measurable
    refine (integrable_const ((η⁻¹)^s)).mono' hM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) ((Complex.abs_re_le_norm _).trans
      (by simpa only [one_div] using (norm_diagonalResolvent_le_inv x j E η hη))) hs.1.le
  have hPF : Integrable (fun x => angularEndpointDifference (f x)) P := angularEndpointDifference.integrable_comp hF
  intro γ
  have hEnd := smallAlphaGammaProfile_realEndpoint hα hs.1 p law j E η hη
  change angularProfileValueEval realAngularEndpoint γ = _ at hEnd
  change ‖γ-angularConstantProfile ((Real.Gamma (1-α/2):ℂ)*removedFractionalDiagonalMoment p law j E η (α/2))‖ ≤ _
  rw [← hEnd]
  change ‖angularEndpointDifference γ‖ ≤ G*2*(4+8*β)*(η⁻¹)^(β-s)*(∫ x, a x ∂P)
  rw [show G*2*(4+8*β)*(η⁻¹)^(β-s) = G*K by unfold K; ring]
  have hγ : γ = (G:ℂ) • ∫ x, f x ∂P := by
    rw [ofReal_smul_angularProfilePair]
    rfl
  rw [hγ,map_smul,← angularEndpointDifference.integral_comp_comm hF,norm_smul,Complex.norm_of_nonneg hG.le]
  have h := integral_mono hPF.norm (hA.const_mul K)
    (norm_angularEndpointDifference_cavityAngularPower_le hα hs · j E η hη)
  rw [integral_const_mul] at h
  calc
    _ ≤ G*(∫ x, ‖angularEndpointDifference (f x)‖ ∂P) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hG.le
    _ ≤ G*(K*∫ x, a x ∂P) := mul_le_mul_of_nonneg_left h hG.le
    _ = _ := by ring

/-- The sole additional fixed-height input for weighted convergence is the
vanishing fractional moment of the real diagonal resolvent. -/
theorem tendsto_smallAlphaGammaProfile_of_realMoment {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2))
    (p : RemovalCutoff α) (law : EntryLaw α) (j : ∀ n : ℕ, Fin (n+1))
    (E η : ℝ) (hη : 0 < η)
    (hReal : Tendsto (fun n : ℕ => ∫ x, |(diagonalResolvent x (j n) E η).re|^s ∂removedLawAtCutoff p law (n+1))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => smallAlphaGammaProfile hα hs.1 p law (j n) E η hη) atTop
      (𝓝 (angularConstantProfile ((Real.Gamma (1-α/2):ℂ)*fixedPoint α ((E:ℂ)+(η:ℂ)*Complex.I)))) := by
  let γ (n : ℕ) := smallAlphaGammaProfile hα hs.1 p law (j n) E η hη
  let u (n : ℕ) := angularConstantProfile ((Real.Gamma (1-α/2):ℂ)*removedFractionalDiagonalMoment p law (j n) E η (α/2))
  let K := Real.Gamma (1-α/2)*2*(4+8*(α/2))*(η⁻¹)^(α/2-s)
  have hRate := hReal.const_mul K
  rw [mul_zero] at hRate
  have hγ : Tendsto (fun n => γ n-u n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => norm_smallAlphaGammaProfile_sub_constantEndpoint_le hα hs p law (j n) E η hη)
      hRate)
  have hU : Tendsto u atTop
      (𝓝 (angularConstantProfile ((Real.Gamma (1-α/2):ℂ)*fixedPoint α ((E:ℂ)+(η:ℂ)*Complex.I)))) :=
    angularConstantProfile.continuous.continuousAt.tendsto.comp
    ((tendsto_removedFractionalDiagonalMoment hα hs p law j E η hη).const_mul (Real.Gamma (1-α/2):ℂ))
  change Tendsto γ atTop _
  simpa only [sub_add_cancel,zero_add] using hγ.add hU

end LevyProbe
