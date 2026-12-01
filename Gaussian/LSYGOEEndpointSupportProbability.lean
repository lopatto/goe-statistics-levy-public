module

public import Gaussian.GOEAdditiveCauchyGrid
public import Gaussian.LSYPaddedEndpointSupportBand

/-! The additive GOE endpoint brackets the same fixed microscopic support. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace LevyProbe

/-- The true additive GOE endpoint at the comparison time has two
finite boundary ranks enclosing any fixed test support, with an
arbitrary-power exceptional probability on every realization. -/
theorem eventually_lsy_goe_endpoint_support_failure_le
    {q ξ ω₀ ω₁ K S : ℝ} (hξ : 0 < ξ) (hξq : ξ < q) (hq₀ : q ≤ ω₀/2)
    (hω₀ : ω₀ ≤ 1) (hω₁ : ω₁ < ω₀/3) (hK : 0 ≤ K) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ K*((n+1:ℕ):ℝ)^(ω₁-1) →
      let N := ((n+1:ℕ):ℝ)
      let ρ := semicircleDensity 0
      ∃ lo hi : Fin (n+1), ((Finset.Icc lo hi).card:ℝ) ≤ 3*N^q ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {x : Ω → Fin (n+1) → ℝ},
        HasLaw x ((gaussianMixture (goe (n+1)) s).map ascendingGOEEigenvalue) P →
        P.real {ω | ¬(N*ρ*x ω lo < -S-1 ∧ S+1 < N*ρ*x ω hi)} ≤ N^(-D) := by
  let ρ := semicircleDensity 0
  have hρ : 0 < ρ := by unfold ρ; rw [semicircleDensity_zero]; positivity
  have hq : 0 < q := hξ.trans hξq
  have hq₁ : q < 1 := by linarith only [hq₀,hω₀]
  have hξ₁ : ξ/2 < 1 := by linarith only [hξ,hξq,hq₁]
  obtain ⟨C,hC,hGrid⟩ := exists_eventually_additive_goe_central_cauchy_grid
    (half_pos hξ) hξ₁ hω₀ hω₁ hK D
  have hSucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have hNlim : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hSucc
  have hPow := ((tendsto_rpow_atTop (half_pos hξ)).comp hNlim).eventually_ge_atTop C
  have hSmall := ((tendsto_rpow_neg_atTop (sub_pos.mpr hq₁)).comp hNlim).eventually_le_const
    (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [eventually_ge_atTop (3:ℕ),hPow,hSmall,hSucc.eventually hGrid,
    eventually_lsy_padded_endpoint_support_bracket (d:=ρ) (D:=ρ) (M:=ρ) (C:=0) (S:=S) (ε:=1)
      hq hξq hρ hρ hρ.le] with n hn hPow hSmall hGrid hBracket
  intro s hs hClock N ρ'
  let i₀ : Fin (n+1) := ⟨n/2,by omega⟩
  let k := ⌊N^q⌋₊
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast Nat.succ_pos n
  have hWidth : N^q ≤ N/8 := by
    have h := mul_le_mul_of_nonneg_right hSmall hN.le
    have hEq : N^(-(1-q))*N = N^q := by
      calc
        _ = N^(-(1-q))*N^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
    change N^(-(1-q))*N ≤ _ at h
    rw [hEq] at h
    linarith only [h]
  have hk : (k:ℝ) ≤ N^q := Nat.floor_le (Real.rpow_nonneg hN.le _)
  have hk' : 8*k ≤ n+1 := by
    have h : (8:ℝ)*(k:ℝ) ≤ ((n+1:ℕ):ℝ) := by
      change (8:ℝ)*(k:ℝ) ≤ N
      linarith only [hk,hWidth]
    exact_mod_cast h
  have hLeft : k ≤ i₀.val := by dsimp only [i₀]; omega
  have hRight : i₀.val+k < n+1 := by dsimp only [i₀]; omega
  let lo : Fin (n+1) := ⟨i₀.val-k,(Nat.sub_le _ _).trans_lt i₀.isLt⟩
  let hi : Fin (n+1) := ⟨i₀.val+k,hRight⟩
  have hLo : (lo:ℝ) = (i₀:ℝ)-(k:ℝ) := Nat.cast_sub hLeft
  have hHi : (hi:ℝ) = (i₀:ℝ)+(k:ℝ) := Nat.cast_add _ _
  have hLd : (lo:ℝ)-((n+1-1)/2:ℕ) = -(k:ℝ) := by
    have hEq : (i₀:ℝ) = (((n+1-1)/2:ℕ):ℝ) := by simp [i₀]
    rw [hLo,← hEq]
    ring
  have hRd : (hi:ℝ)-((n+1-1)/2:ℕ) = (k:ℝ) := by
    have hEq : (i₀:ℝ) = (((n+1-1)/2:ℕ):ℝ) := by simp [i₀]
    rw [hHi,← hEq]
    ring
  have hRange : (k:ℝ) ≤ N^(ω₀/2) :=
    hk.trans (Real.rpow_le_rpow_of_exponent_le hN₁ hq₀)
  have hAbsorb : C*N^(ξ/2-1) ≤ N^(ξ-1) := by
    have h := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hN.le (ξ/2-1))
    change C*N^(ξ/2-1) ≤ N^(ξ/2)*N^(ξ/2-1) at h
    rw [← Real.rpow_add hN,show ξ/2+(ξ/2-1)=ξ-1 by ring] at h
    exact h
  have hSize : ((Finset.Icc lo hi).card:ℝ) ≤ 3*N^q := by
    rw [card_lsy_padded_endpoint_rank_band lo hi i₀ hLo hHi]
    push_cast
    linarith only [hk,Real.one_le_rpow hN₁ hq.le]
  refine ⟨lo,hi,hSize,?_⟩
  intro Ω _ P _ x hX
  obtain ⟨good,hGood,hMass,hGrid⟩ := hGrid s hs hClock
  have hSupport (v : Fin (n+1) → ℝ) (hv : v ∈ good) :
      N*ρ'*v lo < -S-1 ∧ S+1 < N*ρ'*v hi := by
    let γL := -(k:ℝ)/(N*ρ)
    let γU := (k:ℝ)/(N*ρ)
    have hRgl := hGrid v hv lo (by rw [hLd,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]; exact hRange)
    have hRgu := hGrid v hv hi (by rw [hRd,abs_of_nonneg (Nat.cast_nonneg _)]; exact hRange)
    rw [hLd] at hRgl
    rw [hRd] at hRgu
    have hL : |v lo-γL| ≤ N^(ξ-1) := by
      simpa only [γL,div_div] using hRgl.trans hAbsorb
    have hU : |v hi-γU| ≤ N^(ξ-1) := by
      simpa only [γU,div_div] using hRgu.trans hAbsorb
    simpa only [ρ',sub_zero] using hBracket ρ 0 0 γL γU (v lo) (v hi) le_rfl le_rfl
      (by simp) (by unfold γL; rw [neg_div,zero_sub,neg_neg]) (by unfold γU; rw [sub_zero]) hL hU
  have hSubset : {w : Ω | ¬(N*ρ'*x w lo < -S-1 ∧ S+1 < N*ρ'*x w hi)} ⊆ x ⁻¹' goodᶜ := by
    intro w hw
    change x w ∉ good
    exact fun hMem => hw (hSupport _ hMem)
  calc
    _ ≤ P.real (x ⁻¹' goodᶜ) := measureReal_mono hSubset
    _ = ((gaussianMixture (goe (n+1)) s).map ascendingGOEEigenvalue).real goodᶜ := by
      rw [← map_measureReal_apply_of_aemeasurable hX.aemeasurable hGood.compl,hX.map_eq]
    _ ≤ _ := hMass

end LevyProbe
