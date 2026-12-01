module

public import Gaussian.NativeFreeDensityBounds
public import Gaussian.UpperHeightCDFAnchor
public import Gaussian.LargeHeightTraceUniform
import Gaussian.NativeSpectralCount
import Gaussian.PolynomialSpectrumBound
import Gaussian.SchurFluctuationAveragingNativeHighMoments
import Gaussian.WeakDiagonalCorridor
import Gaussian.GOEConditioning

/-! Absolute spectral counts in the centered native bulk window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- For `universalityperturbation2`, the empirical and free cumulative
distribution functions are uniformly close throughout the centered native
energy interval at one permitted deterministic time. The error retains
the explicit polynomial upper-height reference. -/
theorem eventually_gaussianFrom_centered_native_absolute_cdf_arbitraryPowerTail
    {δ A ε q : ℝ} (hδ : 0 < δ) (hδ₄ : δ < 1/4)
    (hA : 1 < A) (hε : 0 < ε) (hq : 0 ≤ q) (p : ℕ) :
    let H := 1/(16*A^2)
    ∃ L > 0, ∃ U > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∀ (u : UpperEntries n) (r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u 0 r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      let η := (n : ℝ)^(4*δ-1)
      let B := L*(n : ℝ)^ε/(n : ℝ)
      let D := U*(n : ℝ)^ε/(n : ℝ)
      let Y := (n : ℝ)^p
      let R := (n : ℝ)^A+(n : ℝ)^2+1
      (gaussianFrom u s).real {x | ∃ E ∈ Icc (-r/2) (r/2),
        4*η*(A+B/η)+3*(B/Real.pi)*Real.log (H/η)+4*η*(C*Real.log n)/Real.pi+
          ((D/Real.pi)*Real.log (Y/H)+(2*R+Real.sqrt s)/(Real.pi*Y)+s/(2*Real.pi*Y^2)) <
        |empiricalSpectralCDF (ascendingGOEEigenvalue x) E -
          (∫ t in Iic E, freeDensity u s t)|} ≤ (n : ℝ)^(-q) := by
  intro H
  let q' := q+2
  have hq' : 0 ≤ q' := by unfold q'; linarith
  have hH : 0 < H := by unfold H; positivity
  have hH₁ : H ≤ 1 := by
    unfold H
    apply (div_le_iff₀ (by positivity : 0 < 16*A^2)).2
    nlinarith only [hA,sq_nonneg (A-1)]
  obtain ⟨L,hL,hLow⟩ :=
    eventually_gaussianFrom_traceResponse_arbitraryPowerTail hδ hδ₄ hA hε hq'
  obtain ⟨U,hU,hHigh⟩ :=
    eventually_gaussianFrom_traceResponse_largeHeight_arbitraryPowerTail
      (q := q') hH hε p
  obtain ⟨C,hC,hFree⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hδ hA
  obtain ⟨n₀,hCorr⟩ := eventually_diagonalCharacteristic_regular_corridor hδ hA
  have hNorm := eventually_gaussianFrom_opNorm_le_add_square_powerTail q'
  have hlim : Tendsto (fun n : ℕ => 2*(n : ℝ)^(4*δ-1)) atTop (𝓝 0) := by
    have hPow := (tendsto_rpow_neg_atTop (show 0 < 1-4*δ by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply,show -(1-4*δ)=4*δ-1 by ring,mul_zero] using
      hPow.const_mul (2 : ℝ)
  refine ⟨L,hL,U,hU,C,hC,?_⟩
  filter_upwards [hLow,hHigh,hFree,hNorm,eventually_ge_atTop (max 2 n₀),
    hlim.eventually (Iio_mem_nhds hH)] with n hLow hHigh hFree hNorm hn hHeight
  intro u r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag η B D Y R
  let N := (n : ℝ)
  let μ := gaussianFrom u s
  let I := Icc (-r/2) (r/2)
  let Op := fun x : UpperEntries n =>
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖
  let low := {x : UpperEntries n | ∃ E ∈ I, ∃ t ∈ Icc η H,
    L*N^ε/(N*t) < ‖traceResolvent x E t-freeStieltjes u s E t‖}
  let high := {x : UpperEntries n | ∃ E ∈ I, ∃ t ∈ Icc H Y,
    U*N^ε/(N*t) < ‖traceResolvent x E t-freeStieltjes u s E t‖}
  let norm := {x : UpperEntries n | Op u+N^2 < Op x}
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hnPos : 0 < n := (by decide : 0 < 2).trans_le hn₂
  letI : Nonempty (Fin n) := ⟨⟨0,hnPos⟩⟩
  letI : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have hN : 0 < N := Nat.cast_pos.mpr hnPos
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast hn₂
  have hY : H ≤ Y := hH₁.trans (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hN₂))
  have hη : 0 < η := Real.rpow_pos_of_pos hN _
  have h2η : 2*η ≤ H := hHeight.le
  have hηH : η ≤ H := by linarith
  have hCorr := hCorr n ((le_max_right _ _).trans hn) hnPos
    u 0 r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag
  have hs : 0 < s := hCorr.1
  have hs₁' : s ≤ 1 := hCorr.2.1.trans (by
    have h := pow_le_pow_left₀ hH.le hH₁ 2
    linarith only [h])
  have hLowProb : μ.real low ≤ N^(-q') := by
    simpa only [μ,low,N,I,zero_sub,zero_add,neg_div] using
      hLow u 0 r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag
  have hHighProb : μ.real high ≤ N^(-q') :=
    hHigh u s (-r/2) (r/2) Y hDiag hs hCorr.2.1 (by linarith) (by linarith) hY le_rfl
  have hNormProb : μ.real norm ≤ N^(-q') := hNorm u hs.le hs₁'
  have hsub : {x : UpperEntries n | ∃ E ∈ I,
      4*η*(A+B/η)+3*(B/Real.pi)*Real.log (H/η)+4*η*(C*Real.log n)/Real.pi+
        ((D/Real.pi)*Real.log (Y/H)+(2*R+Real.sqrt s)/(Real.pi*Y)+s/(2*Real.pi*Y^2)) <
      |empiricalSpectralCDF (ascendingGOEEigenvalue x) E -
        (∫ t in Iic E, freeDensity u s t)|} ⊆ low ∪ (high ∪ norm) := by
    rintro x ⟨E,hE,hbad⟩
    by_contra hnot
    have hnLow : x ∉ low := fun h => hnot (Or.inl h)
    have hnHigh : x ∉ high := fun h => hnot (Or.inr (Or.inl h))
    have hnNorm : x ∉ norm := fun h => hnot (Or.inr (Or.inr h))
    have hTlow (t : ℝ) (ht : t ∈ Icc η H) :
        ‖traceResolvent x E t-freeStieltjes u s E t‖ ≤ B/t := by
      apply le_of_not_gt
      intro he
      exact hnLow ⟨E,hE,t,ht,by simpa only [B,N,div_div] using he⟩
    have hThigh (t : ℝ) (ht : t ∈ Icc H Y) :
        ‖traceResolvent x E t-freeStieltjes u s E t‖ ≤ D/t := by
      apply le_of_not_gt
      intro he
      exact hnHigh ⟨E,hE,t,ht,by simpa only [D,N,div_div] using he⟩
    have himA := (hCorr.2.2 E η
      ⟨by simpa only [I,zero_sub,zero_add,neg_div] using hE,hη,hη.le,hηH⟩).2.1
    have him := im_traceResolvent_le_of_response u x s E η A _ himA (hTlow η ⟨le_rfl,hηH⟩)
    have hF (t : ℝ) (ht : t ∈ Ioc 0 (2*η)) :
        ‖freeStieltjes u s E t‖ ≤ C*Real.log n := by
      have h := hFree u 0 r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag E
        (by simpa only [I,zero_sub,zero_add,neg_div] using hE)
      exact h.2.2 t ⟨ht.1,ht.2.trans h2η⟩
    have hE' : |E| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hE.1,hr₁],by linarith only [hE.2,hr₁]⟩
    have hOp : Op u ≤ N^A := hreg.2.1
    have hOpX : Op x ≤ Op u+N^2 := le_of_not_gt hnNorm
    have hR (z : UpperEntries n) (hz : Op z ≤ N^A+N^2) (i : Fin n) :
        |eigenvalue z i-E| ≤ R := by
      have h := abs_sub_le (eigenvalue z i) 0 E
      simp only [sub_zero,zero_sub,abs_neg] at h
      exact h.trans (add_le_add ((abs_eigenvalue_le_symmetricFill_opNorm z i).trans hz) hE')
    have hRu := hR u (hOp.trans (le_add_of_nonneg_right (sq_nonneg N)))
    have hRx := hR x (hOpX.trans (add_le_add hOp le_rfl))
    have hAnchor := abs_cauchySpectralCDF_sub_freeBranchCDF_le_upperAnchor
      hnPos u x hs E hH hY hThigh hRu hRx
    have hB : 0 ≤ B := by unfold B; positivity
    have hBound := abs_empiricalSpectralCDF_sub_freeBranchCDF_le
      hnPos u x hs E hη h2η hB him hTlow hF hAnchor
    rw [freeBranchCDF_eq_integral_Iic_freeDensity hnPos u hs E] at hBound
    exact (not_lt_of_ge (hBound.trans_eq (by ring))) hbad
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add hLowProb ((measureReal_union_le _ _).trans
    (add_le_add hHighProb hNormProb))).trans ?_
  have hTwo : N^(-q') = N^(-q)/N^2 := by
    unfold q'
    rw [show -(q+2)=-q+(-2) by ring,Real.rpow_add hN,Real.rpow_neg hN.le (2 : ℝ),
      Real.rpow_two]
    rfl
  rw [hTwo]
  have hThree : 3/N^2 ≤ 1 := (div_le_one (sq_pos_of_pos hN)).2
    (by nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN₂ 2])
  calc
    _ = N^(-q)*(3/N^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hThree (by positivity)).trans_eq (mul_one _)

end LevyProbe
