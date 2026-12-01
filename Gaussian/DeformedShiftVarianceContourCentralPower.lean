module

public import Gaussian.DeformedShiftVarianceContourCentralArea
import Gaussian.PolynomialSpectrumBound

/-! The central-area error is uniformly small on the exact Appendix C
native clock, including a shrinking input regularity window.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace LevyProbe

theorem eventually_norm_deformedShiftVarianceContourAreaPair_sub_central_native_le
    {δ A ω₃ ω₁ ωℓ α ξ h : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hh : 0 < h)
    (hω₁ : 0 < ω₁) (hα : 0 ≤ α) (hJump : ω₁ < ωℓ)
    (hGap : ω₁+α < ω₃) (hω₃ : ω₃ < 1) (hξ : ξ ≤ ω₁)
    {density : ℝ≥0} (hρ : 0 < density) (R : ℕ → ℝ)
    (hR : ∀ᶠ n : ℕ in atTop, 8*(n:ℝ)^A ≤ R n) :
    let M (n : ℕ) := ((2*n-1:ℕ):ℝ)
    let compression (n : ℕ) := (n:ℝ)/M n
    let time (n : ℕ) := Real.toNNReal (M n^(ω₁-1)/compression n)
    let cutoff (n : ℕ) := Real.toNNReal (M n^ωℓ/((n:ℝ)*(density:ℝ)))
    let r (n : ℕ) := M n^(ω₁+α-1)/compression n
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      let t := (n:ℝ)^(ω₃-1)
      let ε := (n:ℝ)^(ξ-1)
      let f := deformedShiftGrowingRawHeatProfileTest (time n) density (cutoff n) (r n) (R n)
      let χ := scaledShiftCutoff (R n)
      let S : Set (ℝ × ℝ) := {p | ε ≤ |p.2|}
      ∀ (u : UpperEntries n) (r₀ η₀ H : ℝ),
        0 < r₀ → r₀ ≤ 1 → RegularAt u 0 r₀ η₀ H A → t ≤ (n:ℝ)^(-δ)*r₀^2 →
        let S' := deformedShiftVarianceContourCentralRegion (r₀/4) ε h
        let K := deformedShiftVarianceContourActual u t
        ‖deformedShiftVarianceContourAreaPair f f χ S S K -
          deformedShiftVarianceContourAreaPair f f χ S' S' K‖ ≤ C*(n:ℝ)^((ω₃-1)/2) := by
  intro M compression time cutoff r
  obtain ⟨C,hC,hBound⟩ := exists_norm_deformedShiftVarianceContourAreaPair_growing_sub_central_le hρ
  refine ⟨C/h,div_pos hC hh,?_⟩
  have hρ' : 0 < (density:ℝ) := hρ
  have hScales := eventually_lsy_nativePreimage_profile_scales hω₁ hα hJump hGap hω₃ hξ hρ h hh
  have hRelative := eventually_lsy_deformedContour_relative_width hδ
  have hGrow : Tendsto (fun n : ℕ => 8*(n:ℝ)^A) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<8)).mpr
      ((tendsto_rpow_atTop (by linarith only [hA])).comp tendsto_natCast_atTop_atTop)
  have hSmall : Tendsto (fun n : ℕ => (n:ℝ)^((ω₃-1)/2)) atTop (𝓝 0) := by
    have hLimit : Tendsto (fun n : ℕ => (n:ℝ)^(-(-((ω₃-1)/2)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < -((ω₃-1)/2) by linarith only [hω₃])).comp
        tendsto_natCast_atTop_atTop
    simpa only [neg_neg] using hLimit
  filter_upwards [eventually_gt_atTop (0:ℕ),hScales,hRelative,hR,
    hGrow.eventually (eventually_gt_atTop (max 8 (max h (density:ℝ)⁻¹))),
    hSmall.eventually (Iio_mem_nhds (show 0 < h/4 by positivity))]
    with n hn hS hRel hRN hRbig hTsmall
  intro t ε f χ S u r₀ η₀ H hr₀ hr₁ hReg htWidth S' K
  obtain ⟨hTime,hTime₁,hCut,htr,_,_,_,_,hε,hεt,hεh,hSep⟩ := hS
  let N := (n:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht₁ : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith only [hω₃])
  have hSqrt : Real.sqrt t = N^((ω₃-1)/2) := by
    unfold t N
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 2
    ring
  have hRad (x : ℝ) (hx : x ≤ max 8 (max h (density:ℝ)⁻¹)) : x < R n :=
    (hx.trans_lt hRbig).trans_le hRN
  have h8R := hRad 8 (le_max_left _ _)
  have hhR := hRad h ((le_max_left _ _).trans (le_max_right _ _))
  have hInvR := hRad (density:ℝ)⁻¹ ((le_max_right _ _).trans (le_max_right _ _))
  have hR₀ : 0 < R n := lt_trans (by norm_num : (0:ℝ)<8) h8R
  have hρR : 1 ≤ (density:ℝ)*R n := by
    have hP := mul_le_mul_of_nonneg_left hInvR.le hρ'.le
    rwa [mul_inv_cancel₀ hρ'.ne'] at hP
  have hSpect (j : Fin n) : |eigenvalue u j| ≤ R n/8 :=
    ((abs_eigenvalue_le_symmetricFill_opNorm u j).trans hReg.2.1).trans
      ((le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr (by rw [mul_comm]; exact hRN))
  change 2*r n/(density:ℝ) ≤ t at hSep
  obtain ⟨_,hWidth⟩ := hRel r₀ t (2*r n/(density:ℝ)) hr₀ ht ht₁ hSep htWidth
  have hSqrt₁ : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht₁
  have htS : t ≤ Real.sqrt t := by nlinarith only [Real.sq_sqrt ht.le,hSqrt₁,Real.sqrt_nonneg t]
  have ha : 0 ≤ 2*r n/(density:ℝ) := by
    have hr : 0 ≤ r n := (NNReal.coe_nonneg _).trans htr
    exact div_nonneg (mul_nonneg zero_le_two hr) hρ'.le
  have hq : 2*r n/(density:ℝ) < r₀/4 := by
    change 2*r n/(density:ℝ)+8*Real.sqrt t ≤ r₀/2 at hWidth
    linarith only [hWidth,hSep,ha,htS,hr₀]
  have hSmallT : 4*Real.sqrt t ≤ h := by
    rw [hSqrt]
    linarith only [hTsmall]
  have hBound' := hBound hn u ht (time n) (cutoff n) (r n) hTime hTime₁ hCut htr hR₀ hρR
    (show 0 < r₀/4 by positivity) hq (show r₀/4 < R n by linarith only [hr₁,h8R])
    hε hεh hhR hSmallT (show Real.sqrt t ≤ R n/8 by linarith only [h8R,hSqrt₁]) hSpect
  refine hBound'.trans_eq ?_
  rw [hSqrt]
  ring

end LevyProbe
