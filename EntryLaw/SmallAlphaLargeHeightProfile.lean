module

public import EntryLaw.SmallAlphaImaginaryFixedPoint
public import Limiting.ImaginaryWeightedContraction

/-! The finite weighted profile converges to the constant scalar fixed point at large fixed imaginary height. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

private theorem tendsto_logPower_mul_natPower_zero (K : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (Real.log n)^K * (n:ℝ)^(-a)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop K ha).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun n => ?_)
  change (Real.log n)^K / (n:ℝ)^a = (Real.log n)^K*(n:ℝ)^(-a)
  rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]

private theorem tendsto_fixedHeight_residualRate_zero {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : 0 < s) (p : RemovalCutoff α) (K η : ℝ) :
    Tendsto (fun (n : ℕ) => K*(Real.log n)^K * (((n:ℝ)*η^2)^(-α/8) +
      (n:ℝ)^(-removalComparisonExponent p)+1/((n:ℝ)^(s/2)*η^(α/2)))) atTop (𝓝 0) := by
  have h1 := (tendsto_logPower_mul_natPower_zero K (show 0 < α/8 by linarith [hα.1])).mul_const
    ((η^2)^(-α/8))
  have h2 := tendsto_logPower_mul_natPower_zero K (removalComparisonExponent_pos hα p)
  have h3 := (tendsto_logPower_mul_natPower_zero K (half_pos hs)).mul_const ((η^(α/2))⁻¹)
  have h := ((h1.add h2).add h3).const_mul K
  simp only [zero_mul,add_zero,mul_zero] at h
  apply h.congr
  intro n
  rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _),neg_div,one_div,mul_inv,
    ← Real.rpow_neg (Nat.cast_nonneg _)]
  ring

/-- The weighted residual of `sspzrrpzgamma` vanishes at every fixed positive
height for the actual removed ensemble and any sequence of diagonal sites. -/
theorem tendsto_smallAlphaGammaProfile_residual_fixedHeight {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2))
    (p : RemovalCutoff α) (law : EntryLaw α) (j : ∀ n : ℕ, Fin (n+1))
    (E η : ℝ) (hη : 0 < η) :
    let z := (E:ℂ)+(η:ℂ)*Complex.I
    let γ (n : ℕ) := smallAlphaGammaProfile hα hs.1 p law (j n) E η hη
    Tendsto (fun n => ‖γ n-sourceWeightedUpsilon hα hs z (γ n)‖) atTop (𝓝 0) := by
  intro z γ
  let β := α/2
  let r := 1-β+s
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  have hr : 0 < r := by dsimp [r,β]; linarith [hα.2,hs.1]
  have hrs : 0 ≤ r+β-1 := by dsimp [r]; linarith [hs.1]
  have hrs₁ : r+β-1 ≤ 1 := by dsimp [r,β]; linarith [hα.2,hs.2]
  obtain ⟨ε₀,hε₀,hMom⟩ := exists_removedLaw_fixedHeightMoments (H := ‖z‖) hα hη p law
  let ε := min ε₀ (min (s/(2*α)) ((1+‖z‖)⁻¹))
  have hε : ε ∈ Ioc (0:ℝ) 1 := ⟨lt_min hε₀.1 (lt_min
    (div_pos hs.1 (mul_pos zero_lt_two hα.1)) (by positivity)),
    (min_le_left _ _).trans hε₀.2⟩
  have hε₁ : ε ≤ ε₀ := min_le_left _ _
  have hε₂ : ε ≤ s/(2*α) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : ε ≤ (1+‖z‖)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hZ : ‖z‖ ≤ ε⁻¹ := calc
    _ ≤ 1+‖z‖ := by linarith
    _ ≤ _ := by
      have h := (inv_le_inv₀ (by positivity : 0 < (1+‖z‖)⁻¹) hε.1).2 hε₃
      rwa [inv_inv] at h
  have hPow : 0 < s/α-ε := by
    have hS : 0 < s/α := div_pos hs.1 hα.1
    rw [show 2*α = α*2 by ring,div_mul_eq_div_div] at hε₂
    linarith
  have hShift : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have hHeight : ∀ᶠ m : ℕ in atTop, (m:ℝ)^(ε-s/α) ≤ η := by
    have h := ((tendsto_rpow_neg_atTop hPow).comp tendsto_natCast_atTop_atTop).eventually_le_const hη
    simpa only [Function.comp_apply,neg_sub] using h
  obtain ⟨K,_,hResidual⟩ := eventually_smallAlpha_exactApproximateFixedPoint hα hs hε hβ p law
  let err (n : ℕ) := K*(Real.log (n+1:ℕ))^K * ((((n+1:ℕ):ℝ)*η^2)^(-α/8)+
    ((n+1:ℕ):ℝ)^(-removalComparisonExponent p)+1/(((n+1:ℕ):ℝ)^(s/2)*η^(α/2)))
  have hErr : Tendsto (fun n => 2*err n) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,err] using ((tendsto_fixedHeight_residualRate_zero hα hs.1 p K η).comp hShift).const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hErr
  filter_upwards [hShift.eventually hResidual,hShift.eventually hHeight] with n hRes hHt
  have hM := hMom (j n) E η le_rfl (by rfl)
  have hUpper := (inv_le_inv₀ hε₀.1 hε.1).2 hε₁
  have hBound : angularArcWeightedNorm β r (γ n-sourceWeightedUpsilon hα hs z (γ n)) ≤ err n :=
    (hRes (j n) E η hη hZ hHt (hε₁.trans hM.1) (hM.2.trans hUpper)).1
  exact (norm_angularProfilePair_le_arcWeightedNorm hβ.le hβ₁.le hr.le hrs hrs₁ _).trans
    (mul_le_mul_of_nonneg_left hBound zero_le_two)

private theorem smallAlphaGammaProfile_positive_fixedHeight {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2))
    (p : RemovalCutoff α) (law : EntryLaw α) {n : ℕ} (j : Fin n) (E η : ℝ) (hη : 0 < η) (x : AngularSegment) :
    0 < ((smallAlphaGammaProfile hα hs.1 p law j E η hη).1 x).re := by
  let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  obtain ⟨ε,hε,hMoment⟩ := exists_removedLaw_fixedHeightMoments (H := ‖z‖) hα hη p law
  have h := angularDiagonalMean_re_lower_on_segment (half_pos hα.1)
    (show α/2 < 1 by linarith [hα.2]) hs.1 hε.1
    (removedLawAtCutoff p law n) j E η hη (hMoment j E η le_rfl (by rfl)).1 x
  exact h.1.trans_le h.2

/-- The positive imaginary-axis fixed point attracts the actual weighted
profiles at all sufficiently large fixed heights. The height threshold is
chosen before the cutoff, law, and sequence of diagonal sites. -/
theorem exists_tendsto_smallAlphaGammaProfile_largeImaginary {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : s ∈ Ioo 0 (α/2)) :
    ∃ H : ℝ, 0 < H ∧ ∀ η : ℝ, H ≤ η → ∀ (hη : 0 < η)
      (p : RemovalCutoff α) (law : EntryLaw α) (j : ∀ n : ℕ, Fin (n+1)),
      Tendsto (fun n => smallAlphaGammaProfile hα hs.1 p law (j n) 0 η hη) atTop
        (𝓝 (angularConstantProfile ((Real.Gamma (1-α/2):ℂ)*fixedPoint α ((η:ℂ)*Complex.I)))) := by
  let β := α/2
  let r := 1-β+s
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp [β]; linarith [hα.2]
  have hr : 0 < r := by dsimp [r,β]; linarith [hα.2,hs.1]
  have hr₁ : r < 1 := by dsimp [r,β]; linarith [hs.2]
  obtain ⟨C,_,hCon⟩ := exists_norm_weightedAngularUpsilon_imaginary_sub_const_le hβ hβ₁ hr hr₁
    (sourceWeightedUpsilon_spec hα hs).1 (sourceWeightedUpsilon_spec hα hs).2
  have hZero : Tendsto (fun η : ℝ => C*η^(-(β+β))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by positivity : 0 < β+β)).const_mul C
  obtain ⟨H,hH⟩ := eventually_atTop.1 (hZero.eventually_le_const (by norm_num : 0 < (1/2:ℝ)))
  refine ⟨max H 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro η hηH hη p law j
  let z := (η:ℂ)*Complex.I
  let c := (Real.Gamma (1-β):ℂ)*fixedPoint α z
  let F := angularConstantProfile c
  let γ (n : ℕ) := smallAlphaGammaProfile hα hs.1 p law (j n) 0 η hη
  let U := sourceWeightedUpsilon hα hs z
  have hz : 0 < z.im := by simpa [z,Complex.mul_im] using hη
  have hy := fixedPoint_spec hα.1 hα.2 hz
  have hypos := sectorInterior_phi hα.1 hα.2 hz hy.1
  rw [hy.2] at hypos
  have hc : 0 < c.re := by
    change 0 < ((Real.Gamma (1-β):ℂ)*fixedPoint α z).re
    rw [Complex.re_ofReal_mul]
    exact mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hβ₁)) hypos.1
  have hFix : U F = F := sourceWeightedUpsilon_fixedPoint_imaginary hα hs hη
  have hHalf : C*η^(-(β+β)) ≤ (1/2:ℝ) := hH η ((le_max_left _ _).trans hηH)
  have hDelta (n : ℕ) : ‖U (γ n)-F‖ ≤ (1/2:ℝ)*‖γ n-F‖ := by
    have h := hCon hη (smallAlphaGammaProfile_mem_graph hα hs p law (j n) 0 η hη)
      (smallAlphaGammaProfile_positive_fixedHeight hα hs p law (j n) 0 η hη) c hc
    change ‖U (γ n)-U F‖ ≤ C*η^(-(β+β))*‖γ n-F‖ at h
    rw [hFix] at h
    exact h.trans (mul_le_mul_of_nonneg_right hHalf (norm_nonneg _))
  have hBound (n : ℕ) : ‖γ n-F‖ ≤ 2*‖γ n-U (γ n)‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (γ n) (U (γ n)) F
    linarith [hDelta n]
  have hResidual : Tendsto (fun n => ‖γ n-U (γ n)‖) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,zero_add] using
      tendsto_smallAlphaGammaProfile_residual_fixedHeight hα hs p law j 0 η hη
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hR : Tendsto (fun n => 2*‖γ n-U (γ n)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hResidual.const_mul 2
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hBound) hR

end LevyProbe
