module

public import Gaussian.LSYContractedAffineScales
public import Gaussian.RegularHeightTen
public import Gaussian.FreeQuantileEndpointAffine
public import Gaussian.GOEMinor

/-! Exact matched affine starting data on the original cap-ten corridor. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace LevyProbe

/-- The selected deterministic startup can be recentered at its exact
classical point and dilated to the semicircle density. The resulting
diagonal matrix satisfies the actual cap-ten regularity and its variance
is in the original form of the contracted corridor. -/
theorem exists_eventually_lsy_affine_matched_startup {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let d := δ/8
    ∃ B > 1, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (G g s : ℝ),
      0 < G → G ≤ (n:ℝ)^(-δ) → (n:ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      (n:ℝ)^(δ/2)*g ≤ s → s ≤ (n:ℝ)^(-δ/2)*G^2 →
      ∀ i₀ : Fin n,
      let b := freeClassicalLocation u s i₀
      let a := freeDensity u s b/semicircleDensity 0
      |b| ≤ G/8 → a ∈ Icc (1/A) A →
      let x := a • centeredDiagonalEntries b u
      let r := a*(G/(4*A))
      let η := a*g
      let τ := a^2*s
      0 < r ∧ r ≤ (n:ℝ)^(-d) ∧ (n:ℝ)^(d-1) ≤ η ∧ η ≤ (n:ℝ)^(-d) ∧
      RegularAt x 0 r η 10 B ∧
      (n:ℝ)^d*η ≤ τ ∧ τ ≤ (n:ℝ)^(-d)*r^2 ∧ 0 < τ ∧ τ ≤ 1 ∧
      (∀ i j, i ≠ j → symmetricFill x i j = 0) ∧
      freeClassicalLocation x τ i₀ = 0 ∧ freeDensity x τ 0 = semicircleDensity 0 := by
  intro d
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have hρ : 0 < semicircleDensity 0 := by rw [semicircleDensity_zero]; positivity
  obtain ⟨B,hB,hRegU⟩ := exists_regularAt_centeredDiagonal_scale_uniform
    (aLo:=1/A) (aHi:=A) (high:=10) hA (by positivity) (by norm_num)
  refine ⟨10*B,(by linarith only [hB]),?_⟩
  have hSize := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually_ge_atTop A
  filter_upwards [eventually_ge_atTop (2:ℕ),hSize,eventually_lsy_contracted_affine_scales hδ hA]
    with n hn hSize hScale
  intro u G g s hG hGHi hg hReg hsLo hsHi i₀ b a hb ha x r η τ
  have hN₁ : 1 ≤ (n:ℝ) := by exact_mod_cast ((by norm_num : (1:ℕ)≤2).trans hn)
  have hN : 0 < (n:ℝ) := zero_lt_one.trans_le hN₁
  have hn₀ : 0 < n := Nat.cast_pos.mp hN
  have ha₀ : 0 < a := (by positivity : 0 < 1/A).trans_le ha.1
  have hG₁ : G ≤ 1 := hGHi.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hδ.le))
  have hg₀ : 0 < g := (Real.rpow_pos_of_pos hN _).trans_le hg
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hg₀).trans_le hsLo
  have hg₁ : g ≤ 10 := by
    have hgs : g ≤ s := (le_mul_of_one_le_left hg₀.le (Real.one_le_rpow hN₁ (by positivity))).trans hsLo
    have hs₁ : s ≤ 1 := hsHi.trans
      (mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith only [hδ])) (sq_nonneg G)
        (by nlinarith only [hG,hG₁,mul_le_mul_of_nonneg_left hG₁ hG.le]))
    exact hgs.trans (hs₁.trans (by norm_num))
  have hbN : 1+|b| ≤ (n:ℝ) := by
    have hn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hb,hG₁,hn₂]
  have hContract : G/(4*A) ≤ G/4 :=
    (div_le_div_of_nonneg_left hG.le (by norm_num)
      (by linarith only [hA] : (4:ℝ) ≤ 4*A))
  have hBLeft : -(G/8) ≤ b := (abs_le.mp hb).1
  have hBRight : b ≤ G/8 := (abs_le.mp hb).2
  have hRegion : Icc (b-G/(4*A)) (b+G/(4*A)) ⊆ Icc (0-G) (0+G) :=
    Icc_subset_Icc (by linarith only [hBLeft,hContract,hG]) (by linarith only [hBRight,hContract,hG])
  obtain ⟨hr,hrN,hηL,hηN,hτL,hτU,hτ₀,hτ1,hη1⟩ :=
    hScale a g G s ha.1 ha.2 hG hGHi hg hsLo hsHi
  have hRegOne : RegularAt x 0 r η 1 B :=
    hRegU hReg hbN hSize hg₁ ha.1 ha.2 hRegion
  have hRegTen := regularAt_height_ten_of_one hN₁ hη1 hRegOne
  have hDiag (i j : Fin n) (hij : i ≠ j) : symmetricFill x i j = 0 := by
    have hNE : min i j ≠ max i j := by
      rcases le_total i j with h|h
      · simpa only [min_eq_left h,max_eq_right h] using hij
      · simpa only [min_eq_right h,max_eq_left h] using Ne.symm hij
    simp [x,centeredDiagonalEntries,symmetricFill,diagonalEntries,hNE]
  have hCenter : freeClassicalLocation x τ i₀ = 0 := by
    rw [show x = a • centeredDiagonalEntries b u from rfl,show τ = a^2*s from rfl,
      freeClassicalLocation_scale_centeredDiagonalEntries hn₀ u ha₀ hs b i₀]
    unfold b
    rw [sub_self,mul_zero]
  have hNativeDensity : 0 < freeDensity u s b := (div_pos_iff_of_pos_right hρ).1 ha₀
  have hDensity : freeDensity x τ 0 = semicircleDensity 0 :=
    (freeDensity_scale_centeredDiagonalEntries_match hn₀ u hs hρ hNativeDensity).2.2
  exact ⟨hr,hrN,hηL,hηN,hRegTen,hτL,hτU,hτ₀,hτ1,hDiag,hCenter,hDensity⟩

end LevyProbe
