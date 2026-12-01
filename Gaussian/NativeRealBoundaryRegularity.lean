module

public import Gaussian.FiniteFreeRealTimeContinuity
public import Gaussian.FiniteNativeBoundarySlopeTransfer
public import Gaussian.FreeSpectralCDF

/-! Uniform native density and characteristic stability at zero external height. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- Positive-height Stieltjes estimates agree with the physical boundary
transform as the external height decreases to zero. -/
theorem tendsto_freeStieltjes_native_realBoundary {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    {t : ℝ} (ht : 0 < t) (E : ℝ) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    Tendsto (freeStieltjes u t E) (𝓝[>] (0 : ℝ))
      (𝓝 (finiteFreeRealStieltjes (eigenvalue u) t E)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let v := eigenvalue u
  let m := fun η : ℝ => stieltjesVector v (freeBranchPoint v ht ((E : ℂ)+(η : ℂ)*Complex.I))
  have hCont : Continuous m := (continuous_stieltjesVector_freeBranchPoint v ht).comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have h₀ : m 0 = finiteFreeRealStieltjes v t E := by
    rw [finiteFreeRealStieltjes,finiteFreeRealBranch_of_pos v ht]
    simp [m]
  rw [← h₀]
  apply ((hCont.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with η hη
  exact stieltjesVector_freeBranchPoint_eq_freeStieltjes hn u ht hη

/-- Any uniform positive-height transform bound passes to the real limit. -/
theorem norm_finiteFreeRealStieltjes_le_of_positiveHeight {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    {t H C : ℝ} (ht : 0 < t) (hH : 0 < H) (E : ℝ)
    (hBound : ∀ η ∈ Ioc 0 H, ‖freeStieltjes u t E η‖ ≤ C) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    ‖finiteFreeRealStieltjes (eigenvalue u) t E‖ ≤ C := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hNear : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 H :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hH) fun _ h => ⟨h.1,h.2.le⟩
  exact le_of_tendsto (tendsto_freeStieltjes_native_realBoundary hn u ht E).norm
    (hNear.mono hBound)

/-- Under the original native regularity scales, the positive-height
native corridor supplies a stable real physical branch with positive density. -/
theorem eventually_finiteNativeRealBoundary_stable {δ κ A : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ) (hκ₁ : κ < 1) (hA : 1 < A) :
    let c := 1/A
    let b := min 1 (c/(A*(1+(4*A^2)^2)))
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → (n : ℝ)^(2*δ)*η₀ < r →
      RegularAt u E₀ r η₀ 1 A → (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      0 < t ∧ ∀ E ∈ Icc (E₀-(1-κ)*r) (E₀+(1-κ)*r),
        letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
        let w := finiteFreeRealBranch (eigenvalue u) t E
        c/Real.pi ≤ freeDensity u t E ∧ freeDensity u t E ≤ A/Real.pi ∧
          0 < w.im ∧ b ≤ (1-(t : ℂ)*inversePoleProductAverage (eigenvalue u) w w).re := by
  intro c b
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n₀,hNative⟩ := eventually_diagonalCharacteristic_regular_native hδ hκ hκ₁ hA
  filter_upwards [eventually_ge_atTop n₀] with n hn₀
  intro hn u E₀ r η₀ t hr hr₁ hEta hScale hReg hT₀ hT₁ hDiag
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨ht,-,hB⟩ := hNative n hn₀ hn u E₀ r η₀ t hr hr₁ hEta hScale hReg hT₀ hT₁ hDiag
  refine ⟨ht,?_⟩
  intro E hE
  let v := eigenvalue u
  let w := fun η : ℝ => freeBranchPoint v ht ((E : ℂ)+(η : ℂ)*Complex.I)
  let m := finiteFreeRealStieltjes v t E
  have hW₀ : w 0 = finiteFreeRealBranch v t E := by simp [w,finiteFreeRealBranch_of_pos v ht]
  have hH : 0 < 1-κ*r := by nlinarith only [hκ₁,mul_nonneg hκ.le (sub_nonneg.mpr hr₁)]
  have hNear : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1-κ*r) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hH) fun _ h => ⟨h.1,h.2.le⟩
  have hRegη : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      c ≤ (freeStieltjes u t E η).im ∧ (freeStieltjes u t E η).im ≤ A ∧
      b ≤ (1-(t : ℂ)*inversePoleProductAverage v (w η) (w η)).re := by
    filter_upwards [hNear] with η hη
    have hNativeη := hB E η ⟨hE,hη.1,hη.1.le,hη.2⟩
    refine ⟨hNativeη.1,hNativeη.2.1,?_⟩
    have hZ : 0 < ((E : ℂ)+(η : ℂ)*Complex.I).im := by
      simpa only [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add]
        using hη.1
    have hD := hNativeη.2.2.2
    rw [← freeBranchPoint_eq_subordinatePoint_native u ht hη.1,
      characteristicSlope_eq_one_sub_inversePoleProductAverage,
      inversePoleProductAverage_diagonal_eq_eigenvalue u hDiag (freeBranchPoint_im_pos v ht hZ)] at hD
    exact hD
  have hML : Tendsto (fun η => (freeStieltjes u t E η).im) (𝓝[>] (0 : ℝ)) (𝓝 m.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (tendsto_freeStieltjes_native_realBoundary hn u ht E)
  have hLo : c ≤ m.im := ge_of_tendsto hML (hRegη.mono fun _ h => h.1)
  have hHi : m.im ≤ A := le_of_tendsto hML (hRegη.mono fun _ h => h.2.1)
  have hChar : w 0-(t : ℂ)*m = (E : ℂ) := by
    change w 0-(t : ℂ)*stieltjesVector v (finiteFreeRealBranch v t E) = (E : ℂ)
    rw [← hW₀]
    simpa [w,characteristic] using characteristic_freeBranchPoint v ht (z := (E:ℂ)) (by rw [Complex.ofReal_im])
  have hw : 0 < (w 0).im := by
    have hh := congrArg Complex.im hChar
    rw [Complex.sub_im,Complex.im_ofReal_mul,Complex.ofReal_im] at hh
    exact (sub_eq_zero.mp hh) ▸ mul_pos ht (hc.trans_le hLo)
  have hStab := re_freeBranchStability_boundary_ge_of_eventually v ht E b
    (by simpa only [hW₀,finiteFreeRealBranch_of_pos v ht] using hw) (hRegη.mono fun _ h => h.2.2)
  have hρ : m.im/Real.pi = freeDensity u t E := by
    unfold m finiteFreeRealStieltjes
    rw [finiteFreeRealBranch_of_pos v ht]
    exact im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn u ht E
  refine ⟨?_,?_,hW₀ ▸ hw,?_⟩
  · rw [← hρ]
    exact div_le_div_of_nonneg_right hLo Real.pi_pos.le
  · rw [← hρ]
    exact div_le_div_of_nonneg_right hHi Real.pi_pos.le
  · change b ≤ (1-(t : ℂ)*inversePoleProductAverage v
       (finiteFreeRealBranch v t E) (finiteFreeRealBranch v t E)).re
    rw [finiteFreeRealBranch_of_pos v ht]
    exact hStab

end LevyProbe
