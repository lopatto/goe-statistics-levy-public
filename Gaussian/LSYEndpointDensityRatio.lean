module

public import Gaussian.FreeDensityMatchingError
public import Gaussian.FreeDensityMatchingPower
public import Gaussian.LSYCenterRank

/-! The final raw density ratio and microscopic shift in LSY §7.1. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: any classical label within `Q/N` of the
final target zero has an earlier bulk center. Under the original cap-ten
hypothesis its earlier density and the final unfolding density have
ratio tending to one, and the final microscopic displacement is bounded. -/
theorem exists_eventually_lsy_endpoint_density_ratio_and_shift {δ A ω₀ ω₁ Q : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) (hω₀δ : ω₀ ≤ 2*δ) (hω₁ : 0 < ω₁) (hω₁₀ : ω₁ < ω₀/3)
    (hQ : 0 ≤ Q) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (r g t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ g → RegularAt u 0 r g 10 A →
      (n : ℝ)^δ*g ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ i₀ : Fin n, |freeClassicalLocation u t i₀| ≤ Q/n →
        let t₀ := t-(n : ℝ)^(ω₁-1)
        let b := freeClassicalLocation u t₀ i₀
        let ρ₀ := freeDensity u t₀ b
        let ρ := freeDensity u t 0
        0 < ρ₀ ∧ 0 < ρ ∧ |ρ/ρ₀-1| ≤ C*(n : ℝ)^(-(ω₀-ω₁)/2) ∧
          |(n : ℝ)*ρ*freeClassicalLocation u t i₀| ≤ C := by
  let d := δ/4
  let c := (1/A)/Real.pi
  let uBound := A/Real.pi
  let e := (ω₀-ω₁)/2
  have he : 0 < e := by dsimp only [e]; linarith only [hω₁,hω₁₀]
  have hc : 0 < c := by dsimp only [c]; positivity
  have huBound : 0 < uBound := by dsimp only [uBound]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd₂ : d ≤ δ/2 := by dsimp only [d]; linarith only [hδ]
  have hd₁ : d < δ := by dsimp only [d]; linarith only [hδ]
  have hGapω : ω₁ < 2*δ := by linarith only [hω₁₀,hω₀δ,hδ]
  obtain ⟨CS,CT,hCS,hCT,hMatching⟩ := exists_eventually_abs_matched_freeDensity_sub_le hd hA
  obtain ⟨_,_,hBounds⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hd hA
  let C₀ := (CS*Q+CT/e)/(1/2)
  let C := C₀/c+uBound*Q+1
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hPowSmall := eventually_short_variance_split hδ hω₁ hGapω
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLarge := ((tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).comp hCast).eventually_ge_atTop (8*Q)
  have hDecay := ((tendsto_rpow_neg_atTop (half_pos hδ)).comp hCast).eventually_le_const
    (show (0:ℝ) < 1/32 by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hPowSmall,hLarge,hDecay,hMatching,hBounds]
    with n hn hSplit_n hLarge_n hDecay_n hMatching_n hBounds_n
  intro u r g t hr hr₁ hg hReg htLo htHi hDiag i₀ hi₀
  have hn' : 0 < n := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  let N : ℝ := n
  let t₀ := t-N^(ω₁-1)
  let γ := freeClassicalLocation u t i₀
  let b := freeClassicalLocation u t₀ i₀
  have hN₁ : 1 < N := by
    change 1 < (n : ℝ)
    exact_mod_cast (show 1 < n by omega)
  have hN := zero_lt_one.trans hN₁
  have hP (s : ℝ) : 0 < N^s := Real.rpow_pos_of_pos hN s
  have hg₀ := (hP (δ-1)).trans_le hg
  have ht := (mul_pos (hP δ) hg₀).trans_le htLo
  have hSplit := hSplit_n g r t hr hg htLo htHi
  have hst : t₀ ≤ t := hSplit.2.2.2.1
  have hBase : (1/2)*N^(ω₀-1) ≤ t₀ := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN₁.le (sub_le_sub_right hω₀δ 1)) (by norm_num)).trans
      hSplit.2.2.2.2.2.2.1
  have hs : 0 < t₀ := (mul_pos (by norm_num) (hP _)).trans_le hBase
  have hGap : N^(2*δ)*g ≤ r^2 := by
    calc
      _ = N^δ*(N^δ*g) := by rw [show 2*δ = δ+δ by ring,Real.rpow_add hN,mul_assoc]
      _ ≤ N^δ*t := mul_le_mul_of_nonneg_left htLo (hP δ).le
      _ ≤ N^δ*(N^(-δ)*r^2) := mul_le_mul_of_nonneg_left htHi (hP δ).le
      _ = r^2 := by rw [← mul_assoc,← Real.rpow_add hN,add_neg_cancel,Real.rpow_zero,one_mul]
  have hR : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.le]
  have hg' : N^(d-1) ≤ g := (Real.rpow_le_rpow_of_exponent_le hN₁.le
    (sub_le_sub_right hd₁.le 1)).trans hg
  have hGap' : N^(2*d)*g < r := (mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt hN₁ (by linarith only [hd₁])) hg₀).trans_le (hGap.trans hR)
  have hEarlyLo : N^d*g ≤ t₀ := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hN₁.le hd₂) hg₀.le).trans hSplit.2.2.2.2.1
  have hFinalHi : t ≤ N^(-d)*r := htHi.trans (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hN₁.le (neg_le_neg hd₁.le)) hR (sq_nonneg r) (hP _).le)
  have hReg' : RegularAt u 0 r g 1 A := ⟨hReg.1,hReg.2.1,fun E η h =>
    hReg.2.2 E η ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (by norm_num)⟩⟩
  have hBulkRadius : Q/N ≤ r/8 := by
    have hMinRadius : N⁻¹ ≤ r^2 := by
      rw [← Real.rpow_neg_one]
      calc
        _ ≤ N^(δ-1) := Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith only [hδ])
        _ ≤ g := hg
        _ ≤ N^(2*δ)*g := le_mul_of_one_le_left hg₀.le (Real.one_le_rpow hN₁.le (by positivity))
        _ ≤ _ := hGap
    have hInvRoot : (N^(1/2:ℝ))⁻¹ ≤ r := by
      apply (sq_le_sq₀ (by positivity) hr.le).mp
      rw [inv_pow,← Real.rpow_mul_natCast hN.le,show (1/2:ℝ)*(2:ℕ) = 1 by norm_num,Real.rpow_one]
      exact hMinRadius
    have hGrow : 8*Q ≤ N^(1/2:ℝ) := hLarge_n
    have hInv : Q*(N^(1/2:ℝ))⁻¹ ≤ 1/8 := by
      have h := mul_le_mul_of_nonneg_right hGrow (inv_nonneg.mpr (hP (1/2)).le)
      rw [mul_inv_cancel₀ (hP (1/2)).ne',mul_assoc] at h
      linarith only [h]
    have hSq : (N^(1/2:ℝ))⁻¹*(N^(1/2:ℝ))⁻¹ = N⁻¹ := by
      rw [← mul_inv,← Real.rpow_add hN,show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
    calc
      _ = (Q*(N^(1/2:ℝ))⁻¹)*(N^(1/2:ℝ))⁻¹ := by rw [mul_assoc,hSq,div_eq_mul_inv]
      _ ≤ (1/8)*r := mul_le_mul hInv hInvRoot (by positivity) (by norm_num)
      _ = _ := by ring
  have hSqrt : 4*Real.sqrt t ≤ r/8 := by
    have hSq : Real.sqrt t ≤ N^(-(δ/2))*r := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt ht.le,mul_pow,← Real.rpow_mul_natCast hN.le]
      have hExp : -(δ/2)*(2:ℕ) = -δ := by push_cast; ring
      rwa [hExp]
    have h := mul_le_mul_of_nonneg_right (show N^(-(δ/2)) ≤ 1/32 from hDecay_n) hr.le
    linarith only [hSq,h]
  have hb : |b| ≤ r/4 := by
    have hIn := abs_freeClassicalLocation_sub_initial_le_two_sqrt hn' u hs i₀
    have hOut := abs_freeClassicalLocation_sub_initial_le_two_sqrt hn' u ht i₀
    have hTri := abs_sub_le b (ascendingGOEEigenvalue u i₀) γ
    rw [abs_sub_comm (ascendingGOEEigenvalue u i₀)] at hTri
    have hEnd := abs_add_le (b-γ) γ
    rw [sub_add_cancel] at hEnd
    dsimp only [b,γ] at hTri hEnd ⊢
    linarith only [hIn,hOut,hTri,hEnd,hi₀,hBulkRadius,hSqrt,Real.sqrt_le_sqrt hst]
  have hBulk (z : ℝ) (hz : |z| ≤ r/4) : z ∈ Icc (0-r/2) (0+r/2) :=
    ⟨by linarith only [(abs_le.mp hz).1,hr],by linarith only [(abs_le.mp hz).2,hr]⟩
  have hZero := hBulk 0 (by rw [abs_zero]; positivity)
  have hbMem := hBulk b hb
  have hγMem := hBulk γ (hi₀.trans (hBulkRadius.trans (by linarith only [hr])))
  have hDensS := hBounds_n u 0 r g t₀ hr hr₁ hg' hGap' hReg' hEarlyLo (hst.trans hFinalHi) hDiag b hbMem
  have hDensT := hBounds_n u 0 r g t hr hr₁ hg' hGap' hReg' (hEarlyLo.trans hst) hFinalHi hDiag 0 hZero
  have hRnk : (∫ z in Iic γ, freeDensity u t z) = ∫ z in Iic b, freeDensity u t₀ z := by
    rw [← freeBranchCDF_eq_integral_Iic_freeDensity hn' u ht,← freeBranchCDF_eq_integral_Iic_freeDensity hn' u hs]
    exact (freeBranchCDF_freeClassicalLocation hn' u ht i₀).trans
      (freeBranchCDF_freeClassicalLocation hn' u hs i₀).symm
  have hMatching' := hMatching_n u 0 r g t₀ t hr hr₁ hg' hGap' hReg' hEarlyLo hst hFinalHi hDiag
    b γ 0 (Q/N) hbMem hγMem hZero (by simpa only [zero_sub,abs_neg] using hi₀) hRnk
  have hElapsed : t-t₀ ≤ 1*N^(ω₁-1) := by dsimp only [t₀]; rw [sub_sub_cancel,one_mul]
  have hErr := lsy_freeDensity_matching_error_le_power hN₁.le hω₁.le
    (show ω₁ < ω₀ by linarith only [hω₁,hω₁₀]) (show 0 < (1/2:ℝ) by norm_num) hCS.le hCT.le
    (div_nonneg hQ hN.le) (sub_nonneg.mpr hst) le_rfl hElapsed hBase
  have hDensityErr : |freeDensity u t 0-freeDensity u t₀ b| ≤ C₀*N^(-e) := by
    have hE := hMatching'.trans hErr
    convert hE using 1
    dsimp only [C₀,e]
    ring
  have hBefore : 0 < freeDensity u t₀ b := hc.trans_le hDensS.1
  have hAfter : 0 < freeDensity u t 0 := hc.trans_le hDensT.1
  refine ⟨hBefore,hAfter,?_,?_⟩
  · have hRewrite : freeDensity u t 0/freeDensity u t₀ b-1 =
      (freeDensity u t 0-freeDensity u t₀ b)/freeDensity u t₀ b := by
      field_simp [hBefore.ne']
    have hPow : N^(-e) = N^(-(ω₀-ω₁)/2) := by congr 1; dsimp only [e]; ring
    rw [hRewrite,abs_div,abs_of_pos hBefore,← hPow]
    calc
      _ ≤ (C₀*N^(-e))/c := div_le_div₀ (by positivity) hDensityErr hc hDensS.1
      _ = (C₀/c)*N^(-e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; nlinarith only [mul_nonneg huBound.le hQ])
        (Real.rpow_nonneg hN.le _)
  · rw [abs_mul,abs_of_pos (mul_pos hN hAfter)]
    calc
      _ ≤ (N*uBound)*(Q/N) := mul_le_mul (mul_le_mul_of_nonneg_left hDensT.2.1 hN.le) hi₀
        (abs_nonneg _) (by positivity)
      _ = uBound*Q := by field_simp [hN.ne']
      _ ≤ _ := by dsimp only [C]; linarith only [div_nonneg hC₀.le hc.le]

end LevyProbe
