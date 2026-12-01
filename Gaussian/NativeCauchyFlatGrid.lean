module

public import Gaussian.LSYClassicalGridPowers
public import Gaussian.FreeQuantileNearGrid
public import Gaussian.FreeDensityMatchingError
public import Gaussian.NativeInitialRankBracketing
import Gaussian.NativeFreeDensityBounds

/-! Native centered classical locations match the physical Cauchy lattice. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- `universalityperturbation2`: the deformed endpoint of LSY (3.91).
Once the earlier central density matches the GOE density, the whole
short-time centered classical window differs from the Cauchy lattice
at only the microscopic scale. Its labels stay in the native rigidity window. -/
theorem exists_eventually_native_centered_classical_flat_grid {δ A τ K ω₀ ω₁ : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) (hτ : 0 < τ) (hK : 0 ≤ K) (hGap : ω₁ < ω₀/2) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (r g s t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ g → (n : ℝ)^(2*δ)*g < r →
      RegularAt u 0 r g 1 A → (n : ℝ)^δ*g ≤ s → τ*(n : ℝ)^(ω₀-1) ≤ s →
      s ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 → t-s ≤ K*(n : ℝ)^(ω₁-1) →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → ∀ i₀ : Fin n,
      freeClassicalLocation u s i₀ = 0 → freeDensity u s 0 = semicircleDensity 0 →
      ∀ i : Fin n, |(i : ℝ)-(i₀ : ℝ)| ≤ (n : ℝ)^(ω₀/2) →
        freeClassicalLocation u t i ∈ Icc (-r/4) (r/4) ∧
        |freeClassicalLocation u t i-freeClassicalLocation u t i₀-
          (((i : ℝ)-(i₀ : ℝ))/(n : ℝ))/semicircleDensity 0| ≤ C/n := by
  let c := (1/A)/Real.pi
  let e := ω₀/2-ω₁
  have hc : 0 < c := by dsimp only [c]; positivity
  have he : 0 < e := sub_pos.mpr hGap
  obtain ⟨Cs,hCs,hSpatial⟩ := exists_eventually_freeDensity_native_energy_modulus
    hδ (show 0 < (1/2:ℝ) by norm_num) (by norm_num) hA
  obtain ⟨_,Ct,_,hCt,hMatching⟩ := exists_eventually_abs_matched_freeDensity_sub_le hδ hA
  obtain ⟨_,_,hDensity⟩ := eventually_freeDensity_and_freeStieltjes_native_bounds hδ hA
  let B := Cs/c^3
  let L := Ct/c^2
  let C := (B+L*K/e)/τ
  have hB : 0 < B := by dsimp only [B]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hBulk := eventually_lsy_classical_grid_lt_bulk_mass (ω₀ := ω₀)
    hτ hc (show (0:ℝ) < 1/8 by norm_num)
  have hSqrtSmall := ((tendsto_rpow_neg_atTop (half_pos hδ)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_le_const
      (show (0:ℝ) < 1/32 by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),hSpatial,hMatching,hDensity,hBulk,hSqrtSmall]
    with n hn hSpatial_n hMatching_n hDensity_n hBulk_n hSqrtSmall_n
  intro u r g s t hr hr₁ hg hScale hReg hsLo hsω₀ hst htHiSq hElapsed hDiag i₀ hi₀ hρ i hi
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let N : ℝ := n
  let b := freeClassicalLocation u t i₀
  let d := (i : ℝ)-(i₀ : ℝ)
  let q := d/N
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN := zero_lt_one.trans_le hN₁
  have hs : 0 < s := (mul_pos hτ (Real.rpow_pos_of_pos hN _)).trans_le hsω₀
  have ht := hs.trans_le hst
  have hrpow : 0 ≤ N^(-δ) := Real.rpow_nonneg hN.le _
  have hrSquare : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.le]
  have htHi : t ≤ N^(-δ)*r := htHiSq.trans (mul_le_mul_of_nonneg_left hrSquare hrpow)
  have hsSq : s ≤ r^2 := hst.trans (htHiSq.trans ((mul_le_mul_of_nonneg_right
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le)) (sq_nonneg r)).trans_eq (one_mul _)))
  have hb : |b| ≤ r/8 := by
    have htSqrt : Real.sqrt t ≤ N^(-(δ/2))*r := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt ht.le,mul_pow,← Real.rpow_mul_natCast hN.le]
      have hex : -(δ/2)*(2:ℕ) = -δ := by push_cast; ring
      rw [hex]
      exact htHiSq
    have hSqrt := mul_le_mul_of_nonneg_right
      (show N^(-(δ/2)) ≤ 1/32 from hSqrtSmall_n) hr.le
    have hX := abs_freeClassicalLocation_sub_initial_le_two_sqrt hn u hs i₀
    have hY := abs_freeClassicalLocation_sub_initial_le_two_sqrt hn u ht i₀
    have hTri := abs_sub_le b (ascendingGOEEigenvalue u i₀) 0
    rw [hi₀,zero_sub,abs_neg] at hX
    rw [sub_zero,sub_zero] at hTri
    dsimp only [b] at hTri ⊢
    linarith only [hX,hY,hTri,htSqrt,hSqrt,Real.sqrt_le_sqrt hst]
  have hMem₀ : (0:ℝ) ∈ Icc (0-r/2) (0+r/2) := ⟨by linarith only [hr],by linarith only [hr]⟩
  have hMemb : b ∈ Icc (0-r/2) (0+r/2) :=
    ⟨by linarith only [(abs_le.mp hb).1,hr],by linarith only [(abs_le.mp hb).2,hr]⟩
  have hBand : Icc (b-r/8) (b+r/8) ⊆ Icc (0-r/2) (0+r/2) := by
    intro z hz
    exact ⟨by linarith only [hz.1,(abs_le.mp hb).1,hr],by linarith only [hz.2,(abs_le.mp hb).2,hr]⟩
  have hFloor (z : ℝ) (hz : z ∈ Icc (b-r/8) (b+r/8)) : c ≤ freeDensity u t z :=
    (hDensity_n u 0 r g t hr hr₁ hg hScale hReg (hsLo.trans hst) htHi hDiag z (hBand hz)).1
  have hSlope (z : ℝ) (hz : z ∈ Icc (b-r/8) (b+r/8)) :
      |freeDensity u t z-freeDensity u t b| ≤ Cs/t*|z-b| := by
    have hRad : (1-(1/2:ℝ))*r = r/2 := by ring
    exact hSpatial_n u 0 r g t hr hr₁ hg hScale hReg (hsLo.trans hst) htHi hDiag b z
      (by simpa only [hRad] using hMemb) (by simpa only [hRad] using hBand hz)
  let α := if Even n then (1:ℝ) else 1/2
  let p := ((i₀ : ℝ)+α)/N
  have hRank : (∫ z in Iic b, freeDensity u t z) = p := by
    rw [← freeBranchCDF_eq_integral_Iic_freeDensity hn u ht]
    exact freeBranchCDF_freeClassicalLocation hn u ht i₀
  have hRankEarlier : (∫ z in Iic (0:ℝ), freeDensity u s z) = p := by
    rw [← freeBranchCDF_eq_integral_Iic_freeDensity hn u hs,← hi₀]
    exact freeBranchCDF_freeClassicalLocation hn u hs i₀
  have hRankShift : p+q = ((i : ℝ)+α)/N := by
    dsimp only [p,q,d]
    rw [← add_div]
    congr 1
    ring
  have hq : |q| < c*(r/8) := by
    have hqBound : |q| ≤ N^(ω₀/2-1) := by
      dsimp only [q]
      rw [abs_div,abs_of_pos hN,Real.rpow_sub hN,Real.rpow_one]
      exact div_le_div_of_nonneg_right hi hN.le
    refine hqBound.trans_lt ?_
    convert hBulk_n r s hr hsω₀ hsSq using 1
    ring
  have hLoc := freeQuantile_near_reference_grid_error hn u ht (show 0 < r/8 by positivity)
    hc (div_nonneg hCs.le ht.le) hFloor hSlope hRank hq
  dsimp only at hLoc
  rw [hRankShift] at hLoc
  let v := freeClassicalLocation u t i
  change |v-b| ≤ r/8 ∧ _ ∧ |v-b-q/freeDensity u t b| ≤ (Cs/t/c^3)*q^2 at hLoc
  have hv : v ∈ Icc (-r/4) (r/4) := by
    have h := abs_le.mp hLoc.1
    exact ⟨by linarith only [h.1,(abs_le.mp hb).1],by linarith only [h.2,(abs_le.mp hb).2]⟩
  have hMatched := hMatching_n u 0 r g s t hr hr₁ hg hScale hReg hsLo hst htHi hDiag
    0 b b 0 hMem₀ hMemb hMemb (by simp) (hRank.trans hRankEarlier.symm)
  rw [hρ, mul_zero,zero_add] at hMatched
  have hDensityMatch : |freeDensity u t b-semicircleDensity 0| ≤ Ct*Real.log N*(t-s)/s := hMatched
  have hFloorEarly : c ≤ semicircleDensity 0 := hρ ▸
    (hDensity_n u 0 r g s hr hr₁ hg hScale hReg hsLo (hst.trans htHi) hDiag 0 hMem₀).1
  have hFloorLate := (hDensity_n u 0 r g t hr hr₁ hg hScale hReg (hsLo.trans hst) htHi hDiag b hMemb).1
  have hSpacing : |v-b-q/freeDensity u t b| ≤ B/s*q^2 := hLoc.2.2.trans (by
    rw [div_right_comm Cs t (c^3)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB.le hs hst) (sq_nonneg _))
  have hSwap := abs_sub_inverseDensityGrid_le hc hFloorLate hFloorEarly hSpacing hDensityMatch
  have hPow := lsy_classical_flat_grid_error_le hN₁ hGap hτ hB.le hL.le hK (sub_nonneg.mpr hst) hElapsed hsω₀ hi
  refine ⟨hv,hSwap.trans ?_⟩
  convert hPow using 1
  dsimp only [L,q,d]
  ring

end LevyProbe
