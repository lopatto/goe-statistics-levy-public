module

public import Gaussian.ShortRangeRoundedWideBand
public import Gaussian.ShortRangeWideRankEndpoints
public import Gaussian.ShortRangeNativeMaskGuards
public import Gaussian.DysonPaddedBroadLower
public import Gaussian.DysonPaddedDilation

/-! Cutoff geometry for the auxiliary two-GOE comparison. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- A measured interval of symmetric classical ranks contains the whole
shortened interaction range and its halo. For the auxiliary comparison
its chart has the same center and boundaries for every interpolation label. -/
theorem eventually_lsy_auxiliaryGOE_anchorMask
    {ωℓ ωA ωW q : ℝ} (hℓ : 0 < ωℓ) (hℓA : ωℓ ≤ ωA) (hAW : ωA < ωW)
    (hq : 0 < q) (hq₁ : q ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, ∀ (lo hi il iu : Fin (2*n+1)) (k : ℕ) (W : ℝ),
      let M := ((2*n+1:ℕ):ℝ)
      let origin := dysonPaddedMiddle n
      let K := ⌊W⌋₊
      (lo:ℝ) = (origin:ℝ)-(k:ℝ) → (hi:ℝ) = (origin:ℝ)+(k:ℝ) → W ≤ (k:ℝ) →
      M^ωW ≤ W →
      (∀ i : Fin (2*n+1), i ∈ Icc il iu ↔ |(i:ℝ)-(origin:ℝ)| ≤ W) →
      ∃ k₀ : ℕ, ∃ lAux rAux : Fin (2*n+1),
        W ≤ (k₀:ℝ) ∧ q*(k₀:ℝ) ≤ W/2 ∧
        (lAux:ℝ) = (origin:ℝ)-(k₀:ℝ) ∧ (rAux:ℝ) = (origin:ℝ)+(k₀:ℝ) ∧
        K ≤ origin.val ∧ origin.val+K < 2*n+1 ∧
        (∀ i : Fin (2*n+1), i ∈ Icc il iu ↔ i.val ∈ Icc (origin.val-K) (origin.val+K)) ∧
        1 ≤ ⌊M^ωℓ⌋₊ ∧ ⌊q*(k₀:ℝ)⌋₊+⌊M^ωℓ⌋₊ ≤ K := by
  have hWpos := hℓ.trans_le (hℓA.trans hAW.le)
  have hTop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  filter_upwards [hTop.eventually (eventually_shortRange_native_maskGuards hℓ hℓA hAW hq),
    hTop.eventually (eventually_shortRangeConstant_le_nat_rpow 2 hWpos)] with n hGuard hDim
  intro lo hi il iu k W M origin K hLo hHi hWk hWM hBand
  have hW₂ : 2 ≤ W := (show 2 ≤ M^ωW from hDim).trans hWM
  have hW₀ : 0 ≤ W := by linarith only [hW₂]
  have hLeft : W ≤ (origin.val:ℝ) := by
    have hlo : 0 ≤ (lo:ℝ) := Nat.cast_nonneg _
    change W ≤ (origin:ℝ)
    linarith only [hWk,hLo,hlo]
  have hOut : 2*n+1-1-origin.val = n := by change 2*n+1-1-n = n; omega
  have hRight : W ≤ ((2*n+1-1-origin.val:ℕ):ℝ) := by
    rw [hOut]
    have hhi : (hi:ℝ) ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (by have := hi.isLt; omega : hi.val ≤ 2*n)
    change (hi:ℝ) = (n:ℝ)+(k:ℝ) at hHi
    push_cast at hhi
    linarith only [hHi,hhi,hWk]
  obtain ⟨k₀,lAux,rAux,hK,hFrac,hAuxL,hAuxR⟩ :=
    exists_shortRange_roundedWideBand origin (one_le_two.trans hW₂) hq.le hq₁ hLeft hRight
  have hK₀ : K ≤ origin.val := by exact_mod_cast (Nat.floor_le hW₀).trans hLeft
  have hKR : K ≤ 2*n+1-1-origin.val := by exact_mod_cast (Nat.floor_le hW₀).trans hRight
  have hKn : origin.val+K < 2*n+1 := by have := origin.isLt; omega
  obtain ⟨hL,hR,_,_⟩ := shortRange_wide_rankEndpoints lAux rAux origin il iu hAuxL hAuxR hW₂ hK hBand
  obtain ⟨hell,_,hHalo⟩ := hGuard k₀ W hWM hK hFrac
  refine ⟨k₀,lAux,rAux,hK,hFrac,hAuxL,hAuxR,hK₀,hKn,?_,hell,hHalo⟩
  intro i
  change (il.val ≤ i.val ∧ i.val ≤ iu.val) ↔ i.val ∈ Icc (origin.val-K) (origin.val+K)
  rw [hL,hR]
  rfl

/-- The pure GOE reference window is wide enough for the signed flat
classical grid independently of the good-start event. -/
theorem eventually_lsy_auxiliaryGOE_wideRankScale {δ ω₀ c r : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 < c) (hr : 0 < r) (hω : ω₀/2+δ < 1) :
    ∀ᶠ n : ℕ in atTop,
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      M^(ω₀/2) ≤ M*c*(r*(κ*N^(-δ)))/8 := by
  have hTop : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  filter_upwards [hTop.eventually (eventually_shortRangeConstant_le_nat_rpow (16/(c*r))
    (show 0 < 1-δ-ω₀/2 by linarith only [hω]))] with n hGrow
  intro N M κ
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hM : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos (2*n))
  have hNM : N ≤ M := by unfold N M; push_cast; linarith
  have hMκ : M*κ = N := mul_dysonPaddedEnergyScale n
  have hNeg : M^(-δ) ≤ N^(-δ) := Real.rpow_le_rpow_of_nonpos hN hNM (neg_nonpos.mpr hδ)
  have hGap : M^(ω₀/2) ≤ (c*r/16)*M^(1-δ) := by
    have h := mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hM.le (ω₀/2))
    change (16/(c*r))*M^(ω₀/2) ≤ M^(1-δ-ω₀/2)*M^(ω₀/2) at h
    rw [← Real.rpow_add hM,show 1-δ-ω₀/2+ω₀/2 = 1-δ by ring] at h
    rw [div_mul_eq_mul_div] at h
    have hd := (div_le_iff₀ (mul_pos hc hr)).mp h
    nlinarith only [hd]
  refine hGap.trans ?_
  have hκ : (1/2:ℝ) ≤ κ := (dysonPaddedEnergyScale_bounds n).1
  have hLT : M/2 ≤ N := by
    rw [← hMκ]
    exact (show M/2 = M*(1/2) by ring).le.trans (mul_le_mul_of_nonneg_left hκ hM.le)
  have hm : (M/2)*M^(-δ) ≤ N*N^(-δ) :=
    mul_le_mul hLT hNeg (Real.rpow_nonneg hM.le _) hN.le
  have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ c*r/8)
  have hRpow : M^(1-δ) = M*M^(-δ) := by
    rw [show 1-δ = (1:ℝ)+(-δ) by ring,Real.rpow_add hM,Real.rpow_one]
  rw [hRpow]
  calc
    _ = c*r/8*(M/2*M^(-δ)) := by ring
    _ ≤ c*r/8*(N*N^(-δ)) := hm'
    _ = _ := by rw [← hMκ]; ring

/-- With both endpoint starts matched to the identical deterministic GOE
chart, the near displacement is bounded by the two matching errors. -/
theorem abs_lsy_auxiliaryGOE_start_sub_le_of_common_chart
    {n : ℕ} {x y : Fin n → ℝ} {f : ℝ → ℝ} {lo hi i : Fin n} {e : ℝ}
    (h : ∀ α ∈ Icc (0:ℝ) 1, ∀ i ∈ Icc lo hi,
      |y i+α*(x i-y i)-f i| ≤ e) (hi₀ : i ∈ Icc lo hi) : |x i-y i| ≤ 2*e := by
  have h₀ : |y i-f i| ≤ e := by
    simpa only [zero_mul,add_zero] using h 0 ⟨le_rfl,zero_le_one⟩ i hi₀
  have h₁ : |x i-f i| ≤ e := by
    simpa only [one_mul,add_sub_cancel] using h 1 ⟨zero_le_one,le_rfl⟩ i hi₀
  exact (abs_sub_le _ _ _).trans (by
    rw [abs_sub_comm (f i) (y i)]
    linarith only [h₁,h₀])

end LevyProbe
