module

public import Gaussian.LSYExactPaddedComparisonClock
public import Gaussian.LSYAffineMatchedStartup
public import Gaussian.LSYEndpointDensityRatioWindow
public import Gaussian.DiagonalUpperOperatorNorm

/-! The selected original input determines the exact padded comparison window. -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace LevyProbe

/-- All deterministic scales and endpoint data selected at one original
matrix size. The fixed-energy shifts are in original affine units. -/
def lsyExactAffineComparisonAt {n : ℕ} (u : UpperEntries (n+1)) (G g t : ℝ)
    (d A B Q C ω₀ ω₁ : ℝ) (i₀ : Fin (n+1)) (s : ℝ) : Prop :=
  let N := ((n+1:ℕ):ℝ)
  let M := ((2*n+1:ℕ):ℝ)
  let κ := dysonPaddedEnergyScale n
  let γ := freeClassicalLocation u t i₀
  let b := freeClassicalLocation u s i₀
  let ρ₀ := freeDensity u s b
  let ρ := freeDensity u t 0
  let a := ρ₀/semicircleDensity 0
  let x := a • centeredDiagonalEntries b u
  let r := a*(G/(4*A))
  let η := a*g
  let τ₀ := a^2*s
  let τ := a^2*t
  let h := a^2*(t-s)
  let E := a*(γ-b)
  |γ| ≤ Q/N ∧ |b| ≤ G/8 ∧ 0 < s ∧ s < t ∧ a ∈ Icc (1/A) A ∧
  0 < ρ₀ ∧ 0 < ρ ∧ |ρ/ρ₀-1| ≤ C*N^(-(ω₀-ω₁)/2) ∧ |N*ρ*γ| ≤ C ∧
  r ∈ Ioc 0 (N^(-d)) ∧ η ∈ Icc (N^(d-1)) (N^(-d)) ∧
  RegularAt x 0 r η 10 B ∧ ‖x‖ ≤ N^B ∧ (∀ i j, i ≠ j → symmetricFill x i j = 0) ∧
  τ₀ ∈ Icc (N^d*η) (N^(-d)*r^2) ∧ τ ∈ Icc (N^d*η) (N^(-d)*r^2) ∧ 0 < τ₀ ∧ τ ≤ 1 ∧
  τ₀+h = τ ∧ 0 < h ∧ h ≤ 2*N^(ω₁-1) ∧ κ*h = M^(ω₁-1) ∧
  freeClassicalLocation x τ₀ i₀ = 0 ∧ freeDensity x τ₀ 0 = semicircleDensity 0 ∧
  freeClassicalLocation x τ i₀ = E ∧ |E| ≤ r/8

/-- The same deterministic rank and startup give the actual cap-ten
affine input, the exact padded elapsed clock, the native endpoint
support corridor, and the original density and translation bounds. -/
theorem exists_eventually_lsy_exact_affine_comparison_window
    {δ A ω₀ ω₁ : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hω₀ : ω₀ ≤ 2*δ)
    (hω₁ : 0 < ω₁) (hω₁₁ : ω₁ < 1) (hGap : ω₁ < ω₀) :
    let d := δ/8
    ∃ B Q C : ℝ, 1 < B ∧ 0 < Q ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g t : ℝ),
      0 < G → G ≤ ((n+1:ℕ):ℝ)^(-δ) → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ t → t ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∃ i₀ : Fin (n+1), ∃ s : ℝ, lsyExactAffineComparisonAt u G g t d A B Q C ω₀ ω₁ i₀ s := by
  intro d
  have hd : 0 < d := by unfold d; positivity
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hωδ : ω₁ < 2*δ := hGap.trans_le hω₀
  obtain ⟨Q,hQ,hClock⟩ := exists_eventually_lsy_exact_padded_comparison_clock hδ hA hω₁ hω₁₁ hωδ
  obtain ⟨B,hB,hAffine⟩ := exists_eventually_lsy_affine_matched_startup hδ hA
  obtain ⟨C,hC,hRatio⟩ := exists_eventually_lsy_endpoint_density_ratio_in_short_window
    (K:=2*A^2) hδ hA hω₀ hω₁ hGap (by positivity) hQ.le
  have hSucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨B,Q,C,hB,hQ,hC,?_⟩
  filter_upwards [hClock,hSucc.eventually hAffine,hRatio,
    hSucc.eventually (eventually_lsy_contracted_affine_scales hδ hA),
    eventually_lsy_native_endpoint_center_margin (Q:=0) hd]
    with n hClock hAffine hRatio hScale hMargin
  intro u G g t hG hGHi hg hReg htLo htHi hDiag
  let N := ((n+1:ℕ):ℝ)
  let M := ((2*n+1:ℕ):ℝ)
  let κ := dysonPaddedEnergyScale n
  have hn : 0 < n+1 := Nat.succ_pos n
  have hN : 0 < N := by unfold N; positivity
  have hN₁ : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hM : 0 < M := by unfold M; positivity
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have hG₁ := hGHi.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le))
  obtain ⟨i₀,s,hNear,hb,hs,hst,_,hsLo,hsHi,_,ha,hh,hExact,_⟩ :=
    hClock u G g t hG hG₁ hg hReg htLo htHi hDiag
  let γ := freeClassicalLocation u t i₀
  let b := freeClassicalLocation u s i₀
  let ρ₀ := freeDensity u s b
  let a := ρ₀/semicircleDensity 0
  let x := a • centeredDiagonalEntries b u
  let r := a*(G/(4*A))
  let η := a*g
  let τ₀ := a^2*s
  let τ := a^2*t
  let h := a^2*(t-s)
  let E := a*(γ-b)
  have ha₀ : 0 < a := (by positivity : 0 < 1/A).trans_le ha.1
  have hsWindow : s ∈ Icc (t-2*A^2*N^(ω₁-1)) t :=
    ⟨by linarith only [hh.2],hst.le⟩
  obtain ⟨hρ₀,hρ,hR,hShift⟩ := hRatio u G g t hG hG₁ hg hReg htLo htHi hDiag i₀ hNear s hsWindow
  obtain ⟨hr,hrUp,hηL,hηUp,hRegX,hτ₀L,hτ₀U,hτ₀,_,hDiagX,hCenter,hMatch⟩ :=
    hAffine u G g s hG hGHi hg hReg hsLo hsHi i₀ hb ha
  have htLo' := (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁
      (by linarith only [hδ] : δ/2 ≤ δ)) hg₀.le).trans htLo
  have htHi' := htHi.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁
      (by linarith only [hδ] : -δ ≤ -δ/2)) (sq_nonneg G))
  obtain ⟨_,_,_,_,hτL,hτU,hτ,hτ1,_⟩ := hScale a g G t ha.1 ha.2 hG hGHi hg htLo' htHi'
  have hNorm : ‖x‖ ≤ N^B := by
    rw [norm_upperEntries_eq_euclidean_of_diagonal x hDiagX]
    exact hRegX.2.1
  have hSum : τ₀+h = τ := by unfold τ₀ h τ; ring
  have hh₀ : 0 < h := mul_pos (sq_pos_of_pos ha₀) (sub_pos.mpr hst)
  have hClock' : κ*h = M^(ω₁-1) := by
    unfold κ h
    exact mul_assoc _ _ _ |>.symm.trans hExact
  have hNM : N ≤ M := by unfold N M; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hhN : h ≤ 2*N^(ω₁-1) := by
    have hK := mul_le_mul_of_nonneg_right (dysonPaddedEnergyScale_bounds n).1 hh₀.le
    change (1/2:ℝ)*h ≤ κ*h at hK
    rw [hClock'] at hK
    have hMN := Real.rpow_le_rpow_of_nonpos hN hNM (by linarith only [hω₁₁] : ω₁-1 ≤ 0)
    linarith only [hK,hMN]
  have hGamma : freeClassicalLocation x τ i₀ = E :=
    freeClassicalLocation_scale_centeredDiagonalEntries hn u ha₀ (hs.trans hst) b i₀
  have hSmall : N⁻¹ ≤ r^2 := inv_dimension_le_lsy_bulk_sq hn hd.le hηL hτ₀L hτ₀U
  have hE : |E| ≤ r/8 := by
    rw [← hGamma]
    exact (hMargin r hr hSmall).2 x i₀ τ₀ τ hτ₀
      (by rw [← hSum]; exact le_add_of_nonneg_right hh₀.le) hτU (by rw [hCenter,abs_zero]; positivity)
  exact ⟨i₀,s,hNear,hb,hs,hst,ha,hρ₀,hρ,hR,hShift,⟨hr,hrUp⟩,⟨hηL,hηUp⟩,hRegX,hNorm,hDiagX,
    ⟨hτ₀L,hτ₀U⟩,⟨hτL,hτU⟩,hτ₀,hτ1,hSum,hh₀,hhN,hClock',hCenter,hMatch,hGamma,hE⟩

end LevyProbe
