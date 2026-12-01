module

public import Gaussian.NativeInitialRankBracketing
public import Gaussian.NativeFreeDensityBounds
public import Gaussian.ShortVarianceSplit
public import Gaussian.FreeClassicalRankNearEnergy
import Gaussian.GOEMinor

/-! The rank used in LSY Section 7.1 is in the earlier and final native bulk. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: pick the final classical count near zero
and recenter at the same rank at the earlier variance time. From the
original squared-gap corridor, the earlier center lies well inside the
regular window and its reference matching scale is uniformly positive. -/
theorem exists_eventually_lsy_center_rank {δ A ω₁ : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) (hω₁ : 0 < ω₁) (hω₁δ : ω₁ < 2*δ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (r g t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ g → RegularAt u 0 r g 10 A →
      (n : ℝ)^δ*g ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∃ i₀ : Fin n,
        let t₀ := t-(n : ℝ)^(ω₁-1)
        let b := freeClassicalLocation u t₀ i₀
        let a := freeDensity u t₀ b/semicircleDensity 0
        |freeClassicalLocation u t i₀| ≤ C/n ∧ |b| ≤ r/4 ∧
          1/A ≤ a ∧ a ≤ A ∧ 0 < freeDensity u t 0 := by
  let c := (1/A)/Real.pi
  let C := 2/c
  let d := δ/4
  have hAp := zero_lt_one.trans hA
  have hc : 0 < c := by dsimp only [c]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd₂ : d ≤ δ/2 := by dsimp only [d]; linarith only [hδ]
  have hd₁ : d < δ := by dsimp only [d]; linarith only [hδ]
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRadius := ((tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).comp hCast).eventually_ge_atTop (8*C)
  have hTime := ((tendsto_rpow_neg_atTop (half_pos hδ)).comp hCast).eventually_le_const (show (0:ℝ) < 1/32 by norm_num)
  have hSplit := eventually_short_variance_split hδ hω₁ hω₁δ
  obtain ⟨_,_,hFree⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hd hA
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),hRadius,hTime,hSplit,hFree]
    with n hn hRadius_n hTime_n hSplit_n hFree_n
  intro u r g t hr hr₁ hg hReg htLo htHi hDiag
  let N : ℝ := n
  let t₀ := t-N^(ω₁-1)
  have hnPos : 0 < n := (by omega : 0 < n)
  have hN : 1 < N := by
    change 1 < (n : ℝ)
    exact_mod_cast (show 1 < n by omega)
  have hNp := zero_lt_one.trans hN
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hNp (δ-1)).trans_le hg
  have hPow₀ (q : ℝ) : 0 < N^q := Real.rpow_pos_of_pos hNp q
  have ht : 0 < t := (mul_pos (hPow₀ δ) hg₀).trans_le htLo
  have hSplit' := hSplit_n g r t hr hg htLo htHi
  have hsLoδ : N^(δ/2)*g ≤ t₀ := hSplit'.2.2.2.2.1
  have hst : t₀ ≤ t := hSplit'.2.2.2.1
  have hs : 0 < t₀ := (mul_pos (hPow₀ (δ/2)) hg₀).trans_le hsLoδ
  have hGap : N^(2*δ)*g ≤ r^2 := by
    calc
      _ = N^δ*(N^δ*g) := by rw [show 2*δ = δ+δ by ring, Real.rpow_add hNp,mul_assoc]
      _ ≤ N^δ*t := mul_le_mul_of_nonneg_left htLo (hPow₀ δ).le
      _ ≤ N^δ*(N^(-δ)*r^2) := mul_le_mul_of_nonneg_left htHi (hPow₀ δ).le
      _ = r^2 := by rw [← mul_assoc,← Real.rpow_add hNp,add_neg_cancel,Real.rpow_zero,one_mul]
  have hRsmall : N⁻¹ ≤ r^2 := by
    rw [← Real.rpow_neg_one]
    calc
      _ ≤ N^(δ-1) := Real.rpow_le_rpow_of_exponent_le hN.le (by linarith only [hδ])
      _ ≤ g := hg
      _ ≤ N^(2*δ)*g := le_mul_of_one_le_left hg₀.le
        (Real.one_le_rpow hN.le (by positivity))
      _ ≤ r^2 := hGap
  have hRadius' : C/N ≤ r/8 := by
    have hRoot : (N^(1/2 : ℝ))⁻¹ ≤ r := by
      apply (sq_le_sq₀ (by positivity) hr.le).mp
      rw [inv_pow,← Real.rpow_mul_natCast hNp.le,show (1/2 : ℝ)*(2:ℕ) = 1 by norm_num,Real.rpow_one]
      exact hRsmall
    have hGrow : 8*C ≤ N^(1/2 : ℝ) := hRadius_n
    have hMul := mul_le_mul_of_nonneg_right hGrow (inv_nonneg.mpr (hPow₀ (1/2)).le)
    have hBound : C*(N^(1/2 : ℝ))⁻¹ ≤ 1/8 := by
      rw [mul_inv_cancel₀ (hPow₀ _).ne',mul_assoc] at hMul
      linarith only [hMul]
    have hSquare : (N^(1/2 : ℝ))⁻¹*(N^(1/2 : ℝ))⁻¹ = N⁻¹ := by
      rw [← mul_inv,← Real.rpow_add hNp,show (1/2 : ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
    calc
      _ = (C*(N^(1/2 : ℝ))⁻¹)*(N^(1/2 : ℝ))⁻¹ := by rw [mul_assoc,hSquare,div_eq_mul_inv]
      _ ≤ (1/8)*r := mul_le_mul hBound hRoot (by positivity) (by norm_num)
      _ = _ := by ring
  have hSqrt : 4*Real.sqrt t ≤ r/8 := by
    have htSqrt : Real.sqrt t ≤ N^(-(δ/2))*r := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt ht.le,mul_pow,← Real.rpow_mul_natCast hNp.le]
      have he : -(δ/2)*(2:ℕ) = -δ := by push_cast; ring
      rw [he]
      exact htHi
    have hDecay : N^(-(δ/2)) ≤ 1/32 := hTime_n
    have h := mul_le_mul_of_nonneg_right hDecay hr.le
    linarith only [htSqrt,h]
  have hg' : N^(d-1) ≤ g := (Real.rpow_le_rpow_of_exponent_le hN.le
    (sub_le_sub_right hd₁.le 1)).trans hg
  have hGap' : N^(2*d)*g < r := (mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt hN (by linarith only [hd₁])) hg₀).trans_le
      (hGap.trans (by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.le]))
  have hReg' : RegularAt u 0 r g 1 A := ⟨hReg.1,hReg.2.1,fun E η h =>
    hReg.2.2 E η ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (by norm_num)⟩⟩
  have hLo : N^d*g ≤ t₀ := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hN.le hd₂) hg₀.le).trans hsLoδ
  have hHi : t ≤ N^(-d)*r := htHi.trans (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hN.le (neg_le_neg hd₁.le))
    (by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.le]) (sq_nonneg r) (hPow₀ (-d)).le)
  have hFreeFinal := hFree_n u 0 r g t hr hr₁ hg' hGap' hReg' (hLo.trans hst) hHi hDiag
  have hFreeInitial := hFree_n u 0 r g t₀ hr hr₁ hg' hGap' hReg' hLo (hst.trans hHi) hDiag
  let α := if Even n then (1 : ℝ) else 1/2
  have hα : α ∈ Icc (0:ℝ) 1 := by dsimp only [α]; split <;> norm_num
  have hRadiusDef : 2/(N*c) = C/N := by dsimp only [C]; ring
  have hFloor (z : ℝ) (hz : z ∈ Icc (0-2/(N*c)) (0+2/(N*c))) : c ≤ freeDensity u t z := by
    rw [hRadiusDef] at hz
    exact (hFreeFinal z ⟨by linarith only [hz.1,hRadius',hr],by linarith only [hz.2,hRadius',hr]⟩).1
  obtain ⟨i₀,hi₀⟩ := exists_freeClassicalRank_near_energy hnPos u ht hc hα hFloor
  change |freeClassicalLocation u t i₀-0| ≤ 2/(N*c) at hi₀
  rw [sub_zero,hRadiusDef] at hi₀
  let b := freeClassicalLocation u t₀ i₀
  have hb : |b| ≤ r/4 := by
    have hIn := abs_freeClassicalLocation_sub_initial_le_two_sqrt hnPos u hs i₀
    have hOut := abs_freeClassicalLocation_sub_initial_le_two_sqrt hnPos u ht i₀
    have hTri := abs_sub_le b (ascendingGOEEigenvalue u i₀) (freeClassicalLocation u t i₀)
    rw [abs_sub_comm (ascendingGOEEigenvalue u i₀)] at hTri
    have hBetween := abs_sub_le b (freeClassicalLocation u t i₀) 0
    rw [sub_zero,sub_zero] at hBetween
    have hSqrtTime := Real.sqrt_le_sqrt hst
    dsimp only [b] at hTri hBetween
    linarith only [hIn,hOut,hTri,hBetween,hi₀,hRadius',hSqrt,hSqrtTime]
  have hbMem : b ∈ Icc (0-r/2) (0+r/2) :=
    ⟨by linarith only [(abs_le.mp hb).1,hr],by linarith only [(abs_le.mp hb).2,hr]⟩
  have hZeroMem : (0:ℝ) ∈ Icc (0-r/2) (0+r/2) := ⟨by linarith only [hr],by linarith only [hr]⟩
  have hDensity := hFreeInitial b hbMem
  refine ⟨i₀,hi₀,hb,?_,?_,hc.trans_le (hFreeFinal 0 hZeroMem).1⟩
  · rw [semicircleDensity_zero]
    apply (le_div_iff₀ (by positivity : 0 < 1/Real.pi)).mpr
    convert hDensity.1 using 1
    ring
  · rw [semicircleDensity_zero]
    apply (div_le_iff₀ (by positivity : 0 < 1/Real.pi)).mpr
    convert hDensity.2.1 using 1
    ring

end LevyProbe
