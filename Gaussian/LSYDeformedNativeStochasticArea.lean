module

public import Gaussian.LSYDeformedObservedShiftDamping
public import Gaussian.DeformedShiftVarianceContourCentralPower
public import Gaussian.DeformedShiftT2ResidualFromWick

/-! Return from the measured central T2 comparison to the exact characteristic residual. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

/-- The stochastic estimate comparing the full covariance with the reference
Wick term on the central signed domains. -/
def LSYDeformedNativeStochasticAreaRate (A ω₀ ω₁ : ℝ) : Prop :=
  let εa := min (ω₁/120) ((ω₀/2-ω₁)/64)
  let ωℓ := ω₁+3*εa
  let α := εa/4
  let δ := ω₁/200
  let ρ := (semicircleDensity 0).toNNReal
  ∀ B > (1:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    let N := (n:ℝ)
    let M := ((2*n-1:ℕ):ℝ)
    let κ := N/M
    let t₃ := N^(9*ω₁/5-1)
    let q := Real.toNNReal (M^(ω₁-1)/κ)
    let cutoff := Real.toNNReal (M^ωℓ/(N*(ρ:ℝ)))
    let r := M^(ω₁+α-1)/κ
    let R := N^(A+B+3)
    let f := deformedShiftGrowingRawHeatProfileTest q ρ cutoff r R
    let χ := scaledShiftCutoff R
    let η₀ := N^(4*δ-1)
    ∀ (u : UpperEntries n) (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 →
      N^(δ-1) ≤ η₀ → N^(2*δ)*η₀ < r₀ → RegularAt u 0 r₀ η₀ 10 B →
      N^δ*η₀ ≤ t₃ → t₃ ≤ N^(-δ)*r₀^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ x : ℝ, |x| ≤ N^δ →
        let h := 1/(32*B^2)
        let D := deformedShiftVarianceContourCentralRegion (r₀/4) (N^(5*δ-1)) h
        let μ := gaussianFrom u t₃
        let W := shiftSpectralPhase μ f x
        let ψ := charFun (μ.map (centeredShiftSpectralStatistic μ f)) x
        ‖(∫ p : ℝ×ℝ, helfferDbarTwice f χ p.1 p.2*
              shiftResolventCovariance μ W p.1 p.2) -
          (Complex.I*(x:ℂ)/(2*(Real.pi:ℂ)))*
            deformedShiftVarianceContourAreaPair f f χ D D
              (fun z q => deformedShiftT2ReferenceWick u t₃ z q ψ)‖ ≤ C*N^(-c)

set_option maxHeartbeats 600000 in
/-- Given the stochastic comparison, the deterministic area complement
supplies the characteristic differential equation. The extra frequency factor fits the native power reserve. -/
theorem lsyDeformedNativeAreaRate_of_stochastic
    {A ω₀ ω₁ : ℝ} (hA : 1 < A) (hω₀ : ω₀ ≤ 1) (hω₁ : 0 < ω₁)
    (hSep : ω₁ < ω₀/3) (hStoch : LSYDeformedNativeStochasticAreaRate A ω₀ ω₁) :
    LSYDeformedNativeAreaRate A ω₀ ω₁ := by
  unfold LSYDeformedNativeAreaRate LSYDeformedNativeStochasticAreaRate at *
  intro εa ωℓ α δ ρ B hB
  let ω₃ := 9*ω₁/5
  let ξ := 5*δ
  let h := 1/(32*B^2)
  let R (n : ℕ) := (n:ℝ)^(A+B+3)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hξ : ξ ≤ ω₁ := by dsimp only [ξ,δ]; linarith only [hω₁]
  have hα : 0 < α := by
    dsimp only [α,εa]
    exact div_pos (lt_min (by positivity) (by linarith only [hω₁,hSep])) (by norm_num)
  have hJump : ω₁ < ωℓ := by dsimp only [ωℓ,α] at *; linarith only [hα]
  have hRgap : ω₁+α < ω₃ := by
    have h := min_le_left (ω₁/120) ((ω₀/2-ω₁)/64)
    change εa ≤ ω₁/120 at h
    dsimp only [ω₃,α]
    linarith only [h,hω₁]
  have hω₃ : ω₃ < 1 := by dsimp only [ω₃]; linarith only [hω₀,hSep]
  have hh : 0 < h := by dsimp only [h]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ]; rw [Real.toNNReal_pos,semicircleDensity_zero]; positivity
  have hR : ∀ᶠ n : ℕ in atTop, 8*(n:ℝ)^B ≤ R n := by
    filter_upwards [eventually_gt_atTop (0:ℕ),
      eventually_shortRangeConstant_le_nat_rpow 8 (show 0 < A+3 by linarith only [hA])] with n hn hN
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hh := mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hn'.le B)
    rw [← Real.rpow_add hn',show A+3+B=A+B+3 by ring] at hh
    exact hh
  obtain ⟨X,hX,rx,hrx,hActual⟩ := hStoch B hB
  obtain ⟨Y,hY,hArea⟩ := eventually_norm_deformedShiftVarianceContourAreaPair_sub_central_native_le
    hδ hB hh hω₁ hα.le hJump hRgap hω₃ hξ hρ R hR
  have hProfile := eventually_lsy_nativePreimage_profile_scales hω₁ hα.le hJump hRgap hω₃ hξ hρ h hh
  let ry := (1-ω₃)/2-δ
  have hry : 0 < ry := by dsimp only [ry,ω₃,δ]; linarith only [hω₀,hSep]
  let c := min rx ry
  refine ⟨X+Y/Real.pi,by positivity,c,lt_min hrx hry,?_⟩
  filter_upwards [hActual,hArea,hProfile,eventually_gt_atTop (0:ℕ)] with n hActual hArea hProfile hn
  intro N M κ t₃ q cutoff r Rn f χ η₀ u r₀ hr₀ hr₁ hη₀ hWall hReg htLo htHi hDiag x hx
  let ε := N^(5*δ-1)
  let D := deformedShiftVarianceContourCentralRegion (r₀/4) ε h
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have ht : 0 < t₃ := Real.rpow_pos_of_pos hN _
  have hε : 0 < ε := Real.rpow_pos_of_pos hN _
  have hAbs : Measurable (fun p : ℝ×ℝ => |p.2|) := continuous_abs.measurable.comp measurable_snd
  have hD : MeasurableSet D :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le measurable_const hAbs).inter (measurableSet_le hAbs measurable_const))
  have hHeight (p : ℝ×ℝ) (hp : p ∈ D) : p.2 ≠ 0 := abs_pos.mp (hε.trans_le hp.2.1)
  obtain ⟨hq,_,hCut,_,_,_,_,_,_,_,_,_⟩ := hProfile
  have hf : Measurable f := ((contDiff_scaledShiftCutoff Rn).continuous.mul
    (continuous_goeShiftRawHeatProfileTest hq hρ (hq.trans_le hCut) r)).measurable
  let S : Set (ℝ×ℝ) := {p | ε ≤ |p.2|}
  let K := deformedShiftVarianceContourActual u t₃
  have hDet : ‖deformedShiftVarianceContourAreaPair f f χ D D K-
      deformedShiftVarianceContourAreaPair f f χ S S K‖ ≤ Y*N^((ω₃-1)/2) := by
    rw [norm_sub_rev]
    exact hArea u r₀ η₀ 10 hr₀ hr₁ hReg htHi
  have hEst := norm_deformedShiftCharacteristicAreaResidual_le_of_referenceWick hn u hDiag ht hf ε x
    hD hD hHeight hHeight (hActual u r₀ hr₀ hr₁ hη₀ hWall hReg htLo htHi hDiag x hx) hDet
  refine hEst.trans ?_
  calc
    _ ≤ X*N^(-rx)+(N^δ/Real.pi)*(Y*N^((ω₃-1)/2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hx Real.pi_pos.le) (by positivity))
    _ = X*N^(-rx)+(Y/Real.pi)*N^(-ry) := by
      rw [show N^(-ry) = N^δ*N^((ω₃-1)/2) by
        rw [← Real.rpow_add hN]; congr 1; dsimp only [ry]; ring]
      ring
    _ ≤ X*N^(-c)+(Y/Real.pi)*N^(-c) := add_le_add
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (min_le_left _ _))) hX.le)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg (min_le_right _ _))) (by positivity))
    _ = _ := by ring

end LevyProbe
