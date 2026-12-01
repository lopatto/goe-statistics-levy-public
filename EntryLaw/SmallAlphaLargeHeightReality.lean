module

public import EntryLaw.SmallAlphaLargeHeightProfile
public import Limiting.RightHalfPlanePower

/-! The rotated resolvent becomes asymptotically real at large fixed imaginary height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace LevyProbe

private theorem smallAlphaGammaProfile_center_re {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : 0 < s) (p : RemovalCutoff α) (law : EntryLaw α)
    {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) :
    ((smallAlphaGammaProfile hα hs p law j E η hη).1 angularSegmentCenter).re =
      Real.Gamma (1-α/2) * ∫ x, ((diagonalResolvent x j E η).im)^(α/2) ∂removedLawAtCutoff p law n := by
  let L : AngularProfilePair →L[ℝ] ℝ :=
    Complex.reCLM.comp ((angularProfileValueEval angularSegmentCenter).restrictScalars ℝ)
  let β := α/2
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  let P := removedLawAtCutoff p law n
  let F (x : UpperEntries n) := cavityAngularPower hβ hβ₁ hs (rotatedDiagonalResolvent x j E η hη)
  have hI : Integrable F P := integrable_cavityAngularPower_diagonal hβ hβ₁ hs P j E η hη
  change L (Real.Gamma (1-β) • ∫ x, F x ∂P) = _
  rw [L.map_smul,smul_eq_mul,← L.integral_comp_comm hI]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  let z := -Complex.I*diagonalResolvent x j E η
  have hz : z.re = (diagonalResolvent x j E η).im := by simp [z,Complex.mul_re]
  change (angularPairing z (normalizedAngularDirection angularSegmentCenter)^(β:ℂ)).re = _
  rw [angularPairing_normalizedAngularDirection, hz]
  have hZero : 2*(angularSegmentCenter:ℝ)-1 = 0 := by norm_num [angularSegmentCenter]
  rw [hZero,mul_zero,Complex.ofReal_zero,mul_zero,add_zero,
    ← Complex.ofReal_cpow (diagonalResolvent_im_pos x j E η hη).le,Complex.ofReal_re]

/-- The `localsmallalpha` initialization holds first on a positive real interval of
imaginary spectral heights. The cutoff, law, site, and real moment exponent
are arbitrary after the height threshold is chosen. -/
theorem exists_tendsto_removedLaw_real_diagonal_rpow_largeImaginary {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) :
    ∃ H : ℝ, 0 < H ∧ ∀ η : ℝ, H ≤ η → ∀ (_hη : 0 < η)
      (p : RemovalCutoff α) (law : EntryLaw α) (j : ∀ n : ℕ, Fin (n+1))
      (q : ℝ), 0 < q →
      Tendsto (fun n => ∫ x, |(diagonalResolvent x (j n) 0 η).re|^q ∂removedLawAtCutoff p law (n+1))
        atTop (𝓝 0) := by
  obtain ⟨H,hH,hProfile⟩ := exists_tendsto_smallAlphaGammaProfile_largeImaginary hα hs
  refine ⟨H,hH,?_⟩
  intro η hHeight hη p law j q hq
  let Ω (n : ℕ) := UpperEntries (n+1)
  let μ (n : ℕ) := removedLawAtCutoff p law (n+1)
  let : ∀ n : ℕ, IsProbabilityMeasure (μ n) := fun n => by dsimp [μ]; infer_instance
  let X (n : ℕ) (x : Ω n) := -Complex.I*diagonalResolvent x (j n) 0 η
  let β := α/2
  let Γ := Real.Gamma (1-β)
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)
  have hX (n : ℕ) : Continuous (X n) :=
    (continuous_resolventEntry (j n) (j n) 0 η hη.ne').const_mul (-Complex.I)
  have hNorm (n : ℕ) (x : Ω n) : ‖X n x‖ ≤ η⁻¹ := by
    simpa only [X,norm_mul,norm_neg,Complex.norm_I,one_mul,one_div] using
      norm_diagonalResolvent_le_inv x (j n) 0 η hη
  have hReEq (n : ℕ) (x : Ω n) : (X n x).re = (diagonalResolvent x (j n) 0 η).im := by
    simp [X,Complex.mul_re]
  have hRe (n : ℕ) (x : Ω n) : 0 < (X n x).re :=
    (hReEq n x).symm ▸ diagonalResolvent_im_pos x (j n) 0 η hη
  have hPower (n : ℕ) : Integrable (fun x => (X n x)^(β:ℂ)) (μ n) := by
    have hCont : Continuous (fun x => (X n x)^(β:ℂ)) := by
      apply continuous_iff_continuousAt.2
      intro x
      have h := (Complex.hasStrictDerivAt_cpow_const
        (Complex.mem_slitPlane_iff.2 (Or.inl (hRe n x))) (c := (β:ℂ))).hasDerivAt.continuousAt
      exact h.comp (hX n).continuousAt
    refine (integrable_const ((η⁻¹)^β)).mono' hCont.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) (hNorm n x) hβ.le
  have hRealPower (n : ℕ) : Integrable (fun x => (X n x).re^β) (μ n) := by
    have hM : Measurable (fun x => (X n x).re^β) :=
      (measurable_rpow_const β).comp (Complex.continuous_re.comp (hX n)).measurable
    refine (integrable_const ((η⁻¹)^β)).mono' hM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hRe n x).le _)]
    exact Real.rpow_le_rpow (hRe n x).le ((Complex.re_le_norm _).trans (hNorm n x)) hβ.le
  have hGapI (n : ℕ) : Integrable (fun x => ((X n x)^(β:ℂ)).re-(X n x).re^β) (μ n) :=
    (Complex.reCLM.integrable_comp (hPower n)).sub (hRealPower n)
  let γ (n : ℕ) := smallAlphaGammaProfile hα hs.1 p law (j n) 0 η hη
  let c := (Γ:ℂ)*fixedPoint α ((η:ℂ)*Complex.I)
  let a : AngularSegment := ⟨1,zero_le_one,le_rfl⟩
  let b := angularSegmentCenter
  have hγ : Tendsto γ atTop (𝓝 (angularConstantProfile c)) := hProfile η hHeight hη p law j
  have hVal (v : AngularSegment) : Tendsto (fun n => ((γ n).1 v).re) atTop (𝓝 c.re) :=
    (Complex.reCLM.continuous.comp (angularProfileValueEval v).continuous).continuousAt.tendsto.comp hγ
  have hDiff : Tendsto (fun n => ((γ n).1 a).re-((γ n).1 b).re) atTop (𝓝 0) := by
    simpa only [sub_self] using (hVal a).sub (hVal b)
  have hEq (n : ℕ) : ((γ n).1 a).re-((γ n).1 b).re =
      Γ * ∫ x, ((X n x)^(β:ℂ)).re-(X n x).re^β ∂μ n := by
    rw [show (γ n).1 a = (Γ:ℂ)*removedFractionalDiagonalMoment p law (j n) 0 η β from
        smallAlphaGammaProfile_realEndpoint hα hs.1 p law (j n) 0 η hη,
      show ((γ n).1 b).re = Γ * ∫ x, ((diagonalResolvent x (j n) 0 η).im)^β ∂μ n from
        smallAlphaGammaProfile_center_re hα hs.1 p law (j n) 0 η hη,
      Complex.re_ofReal_mul]
    change Γ * Complex.reCLM (∫ x, (X n x)^(β:ℂ) ∂μ n) -
      Γ * (∫ x, ((diagonalResolvent x (j n) 0 η).im)^β ∂μ n) = _
    have hD := integral_sub (Complex.reCLM.integrable_comp (hPower n)) (hRealPower n)
    simp only [Complex.reCLM_apply] at hD
    rw [← Complex.reCLM.integral_comp_comm (hPower n), hD]
    simp only [hReEq,Complex.reCLM_apply]
    ring
  have hGap : Tendsto (fun n => ∫ x, ((X n x)^(β:ℂ)).re-(X n x).re^β ∂μ n) atTop (𝓝 0) := by
    have h := hDiff.const_mul Γ⁻¹
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [hEq n,← mul_assoc,inv_mul_cancel₀ hΓ.ne',one_mul]
  have hM := tendsto_integral_abs_im_rpow_of_fractional_gap hβ hβ₁ hq (inv_nonneg.mpr hη.le)
    μ X (fun n => (hX n).measurable) hNorm (fun n x => (hRe n x).le) hGapI hGap
  apply hM.congr
  intro n
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [X,Complex.mul_im]

end LevyProbe
