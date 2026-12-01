module

public import Gaussian.LSYClassicalEndpointBand
public import Gaussian.LSYPaddedEndpointSupportBand
public import Gaussian.LSYClassicalGridPowers
public import Gaussian.NativeDensitySecondBounds
public import Gaussian.NativeFreeCDFRankMargins
public import Gaussian.NativeInitialRankBracketing
public import Gaussian.LSYCenteredInterpolationCutoff

/-! The original deformed fixed energy has an actual symmetric support band. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- A true native classical label in the inner bulk has enough finite ranks
on both sides for the actual compact test. The selected boundary ranks
have exact offsets and physical spacing under the original assumptions. -/
theorem eventually_lsy_native_endpoint_classical_band
    {δ A q : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hq : 0 < q) (hqδ : q ≤ δ) :
    let c := (1/A)/Real.pi
    let D := A/Real.pi
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g s : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ s → s ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ center : Fin (n+1), |freeClassicalLocation u s center| ≤ G/8 →
      let N := ((n+1:ℕ):ℝ)
      let k := ⌊N^q⌋₊
      let γ := freeClassicalLocation u s
      c ≤ freeDensity u s 0 ∧ freeDensity u s 0 ≤ D ∧
      ∃ lo hi : Fin (n+1),
        (lo:ℝ) = (center:ℝ)-(k:ℝ) ∧ (hi:ℝ) = (center:ℝ)+(k:ℝ) ∧
        (γ lo) ∈ Icc (-(G/4)) (G/4) ∧ (γ hi) ∈ Icc (-(G/4)) (G/4) ∧
        (k:ℝ)/(N*D) ≤ γ center-γ lo ∧ (k:ℝ)/(N*D) ≤ γ hi-γ center ∧
        ((Finset.Icc lo hi).card : ℝ) ≤ 3*N^q := by
  intro c D
  have hc : 0 < c := by unfold c; positivity
  have hD : 0 < D := by unfold D; positivity
  have hSucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have hNlim : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hSucc
  have hLarge := ((tendsto_rpow_atTop hq).comp hNlim).eventually_ge_atTop (2:ℝ)
  have hPow := hSucc.eventually (eventually_lsy_classical_grid_lt_bulk_mass (ω₀:=2*δ)
    (show 0 < (1:ℝ) by norm_num) hc (show 0 < (1/16:ℝ) by norm_num))
  have hDensity := hSucc.eventually (eventually_freeDensity_native_first_second_bounds hδ hA)
  filter_upwards [hLarge,hPow,hDensity] with n hLarge hPow hDensity
  intro u G g s hG hG₁ hg hReg hsLo hsHi hDiag center hNear N k γ
  have hn : 0 < n+1 := Nat.succ_pos _
  let _ : Nonempty (Fin (n+1)) := ⟨⟨0,hn⟩⟩
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hP (e : ℝ) : 0 < N^e := Real.rpow_pos_of_pos hN _
  have hs : 0 < s := (mul_pos (hP δ) ((hP (δ-1)).trans_le hg)).trans_le hsLo
  have hsBase : 1*N^(2*δ-1) ≤ s := by
    rw [one_mul,show 2*δ-1 = δ+(δ-1) by ring,Real.rpow_add hN]
    exact (mul_le_mul_of_nonneg_left hg (hP δ).le).trans hsLo
  have hsG : s ≤ G^2 := hsHi.trans
    (mul_le_of_le_one_left (sq_nonneg G) (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith only [hδ])))
  have hPower : N^δ < N*c*(G/16) := by
    have h := hPow G s hG hsBase hsG
    have he : 2*δ/2-1 = δ-1 := by ring
    rw [he,Real.rpow_sub hN,Real.rpow_one] at h
    exact ((div_lt_iff₀ hN).1 h).trans_eq (by ring)
  have hWidth : N^q < N*c*(G/16) :=
    (Real.rpow_le_rpow_of_exponent_le hN₁ hqδ).trans_lt hPower
  have hBig : (2:ℝ) ≤ N^q := hLarge
  let E := γ center
  let p := if Even (n+1) then (1:ℝ) else 1/2
  let F (e : ℝ) := freeBranchCDF (eigenvalue u) hs (e:ℂ)
  let R := G/8
  have hp : p ∈ Icc (0:ℝ) 1 := by unfold p; split <;> norm_num
  have hE : |E| ≤ G/8 := hNear
  have hRank : F E = ((center:ℝ)+p)/N := freeBranchCDF_freeClassicalLocation hn u hs center
  have hF : Continuous F := (continuous_freeBranchCDF (eigenvalue u) hs).comp Complex.continuous_ofReal
  have hM : Monotone F := monotone_freeBranchCDF _ hs
  have hBulk (w : ℝ) (hw : w ∈ Icc (-(G/2)) (G/2)) :
      HasDerivAt F (freeDensity u s w) w ∧ freeDensity u s w ∈ Icc c D := by
    have h := hDensity u 0 G g s hG hG₁ hg (regularAt_height_one_of_ten hReg)
      hsLo hsHi hDiag w (by simpa only [zero_sub,zero_add,neg_div] using hw)
    exact ⟨hasDerivAt_freeBranchCDF_real hn u hs w,h.1,h.2.1⟩
  have hInner (w : ℝ) (hw : w ∈ Icc (E-R) (E+R)) : w ∈ Icc (-(G/2)) (G/2) := by
    have hEL := (abs_le.mp hE).1
    have hER := (abs_le.mp hE).2
    dsimp only [R] at hw
    exact ⟨by linarith only [hEL,hw.1,hG],by linarith only [hER,hw.2,hG]⟩
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨hStart,hLabels,hSpacing⟩ := lsy_classical_label_band_of_density hF hM hN hR hc hD hRank
    (fun w hw => hBulk w (hInner w hw))
  let F₀ (r : ℝ) := F (E+r)
  have hRankMargin := density_mul_radius_le_nativeRank_margins hN hR.le
    (fun w _ => freeBranchCDF_real_mem_Icc _ hs (E+w))
    (F:=F₀) (ρ:=fun w => freeDensity u s (E+w))
    (fun w hw => by
      have hMem : E+w ∈ Icc (E-R) (E+R) := ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
      obtain ⟨hD₀,hCD⟩ := hBulk _ (hInner _ hMem)
      have hID : HasDerivAt (fun v : ℝ => E+v) 1 w := by simpa using (hasDerivAt_id' w).const_add E
      exact ⟨by simpa only [F₀,Function.comp_def,mul_one] using hD₀.comp w hID,hCD.1⟩)
    (by simpa only [F₀,add_zero] using hRank)
  have hkUpper : (k:ℝ) ≤ N^q := Nat.floor_le (hP q).le
  have hOne : (1:ℝ) ≤ (k:ℝ) := by
    exact_mod_cast (Nat.le_floor (by simpa only [Nat.cast_one] using (by linarith only [hBig] : (1:ℝ) ≤ N^q)) :
      1 ≤ ⌊N^q⌋₊)
  have hkBand : (k:ℝ) < N*c*(R/2) := hkUpper.trans_lt (hWidth.trans_eq (by unfold R; ring))
  have hkRank : 2*(k:ℝ) < c*N*R := by linarith only [hkBand,mul_comm N c]
  have hkLeft : k ≤ center.val := by
    exact_mod_cast (show (k:ℝ) ≤ (center:ℝ) by linarith only [hkRank,hRankMargin.1,hp.2,hOne])
  have hkRight : center.val+k < n+1 := by
    have h : (center:ℝ)+(k:ℝ) < ((n+1:ℕ):ℝ) := by
      change (center:ℝ)+(k:ℝ) < N
      linarith only [hkRank,hRankMargin.2,hp.1,hOne]
    exact_mod_cast h
  let lo : Fin (n+1) := ⟨center.val-k,(Nat.sub_le _ _).trans_lt center.isLt⟩
  let hi : Fin (n+1) := ⟨center.val+k,hkRight⟩
  have hLo : (lo:ℝ) = (center:ℝ)-(k:ℝ) := Nat.cast_sub hkLeft
  have hHi : (hi:ℝ) = (center:ℝ)+(k:ℝ) := Nat.cast_add _ _
  have hLc : (lo:ℝ) ≤ (center:ℝ) := by linarith only [hLo,hOne]
  have hUc : (center:ℝ) ≤ (hi:ℝ) := by linarith only [hHi,hOne]
  have hLoBand : |(lo:ℝ)-(center:ℝ)| < N*c*(R/2) := by
    rw [hLo,sub_sub_cancel_left,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hkBand
  have hHiBand : |(hi:ℝ)-(center:ℝ)| < N*c*(R/2) := by
    rw [hHi,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hkBand
  have hCenBand : |(center:ℝ)-(center:ℝ)| < N*c*(R/2) := by rw [sub_self,abs_zero]; positivity
  have hEq (i : Fin (n+1)) : classicalSpectralLabel F N p i = γ i := by
    have hEqF : F = fun e => ∫ z in Iic e, freeDensity u s z :=
      funext fun e => freeBranchCDF_eq_integral_Iic_freeDensity hn u hs e
    rw [hEqF]
    rfl
  have hIn (i : Fin (n+1)) (hi : |(i:ℝ)-(center:ℝ)| < N*c*(R/2)) : γ i ∈ Icc (-(G/4)) (G/4) := by
    have h := (hLabels i hi).1
    rw [hEq i] at h
    dsimp only [R] at h
    exact ⟨by linarith only [h.1,(abs_le.mp hE).1,hG],
      by linarith only [h.2,(abs_le.mp hE).2,hG]⟩
  have hLeft := (hSpacing lo center hLoBand hCenBand hLc).1
  have hRight := (hSpacing center hi hCenBand hHiBand hUc).1
  rw [hEq lo,hEq center] at hLeft
  rw [hEq center,hEq hi] at hRight
  have hLd : (center:ℝ)-(lo:ℝ) = (k:ℝ) := by rw [hLo]; ring
  have hRd : (hi:ℝ)-(center:ℝ) = (k:ℝ) := by rw [hHi]; ring
  rw [hLd] at hLeft
  rw [hRd] at hRight
  refine ⟨(hBulk 0 (by constructor <;> linarith only [hG])).2.1,
    (hBulk 0 (by constructor <;> linarith only [hG])).2.2,
    lo,hi,hLo,hHi,hIn lo hLoBand,hIn hi hHiBand,hLeft,hRight,?_⟩
  rw [card_lsy_padded_endpoint_rank_band lo hi center hLo hHi]
  push_cast
  linarith only [hkUpper,hBig]

end LevyProbe
