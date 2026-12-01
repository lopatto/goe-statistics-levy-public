module

public import Gaussian.FreeSpectralCDF
import Gaussian.WeakDiagonalCorridor

/-! The free density bounds and logarithmic transform bound in the native window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace LevyProbe

/-- Lower bounds on the imaginary characteristic pass to the exact
boundary values of the manuscript's free density. -/
theorem freeDensity_bounds_of_positive_height {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    {s H : ℝ} (hs : 0 < s) (hH : 0 < H) (E c A : ℝ)
    (h : ∀ η ∈ Ioc 0 H, c ≤ (freeStieltjes u s E η).im ∧
      (freeStieltjes u s E η).im ≤ A) :
    c/Real.pi ≤ freeDensity u s E ∧ freeDensity u s E ≤ A/Real.pi := by
  let l := 𝓝[Ioi (0 : ℝ)] 0
  haveI : NeBot l := nhdsWithin_Ioi_neBot le_rfl
  have hlim := (finiteEmpirical_subordinationBoundary n u s hn hs).2.2 E
  have hnear : ∀ᶠ η in l, η ∈ Ioc 0 H := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds hH)] with η hη hη'
    exact ⟨hη,hη'.le⟩
  exact ⟨ge_of_tendsto hlim (hnear.mono fun η hη =>
    div_le_div_of_nonneg_right (h η hη).1 Real.pi_pos.le),
    le_of_tendsto hlim (hnear.mono fun η hη =>
      div_le_div_of_nonneg_right (h η hη).2 Real.pi_pos.le)⟩

/-- `gijtgi`: in the native energy window the free density has positive
upper and lower bounds, and the physical transform grows at most logarithmically
in size down to the real axis. -/
theorem eventually_freeDensity_and_freeStieltjes_native_bounds
    {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let H := 1/(16*A^2)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u E₀ r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ E ∈ Icc (E₀-r/2) (E₀+r/2),
        (1/A)/Real.pi ≤ freeDensity u s E ∧ freeDensity u s E ≤ A/Real.pi ∧
          ∀ η ∈ Ioc 0 H, ‖freeStieltjes u s E η‖ ≤ C*Real.log n := by
  intro H
  obtain ⟨C, hC, n₀, hregAll⟩ := deterministicGaussianLaw_with_characteristicInput
    δ (1/2) A hδ (by norm_num) (by norm_num) hA
  obtain ⟨n₁, hcorr⟩ := eventually_diagonalCharacteristic_regular_corridor hδ hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max n₀ n₁))] with n hn
  intro u E₀ r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag E hE
  have hnPos : 0 < n := (le_max_left 1 _).trans hn
  have hn₀ : n₀ ≤ n := (le_max_left n₀ n₁).trans ((le_max_right 1 _).trans hn)
  have hn₁ : n₁ ≤ n := (le_max_right n₀ n₁).trans ((le_max_right 1 _).trans hn)
  have hC' := hcorr n hn₁ hnPos u E₀ r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag
  have hH : 0 < H := by dsimp [H]; positivity
  have hHhalf : H ≤ 1/2 := by
    unfold H
    apply (div_le_iff₀ (by positivity : 0 < 16*A^2)).2
    nlinarith only [hA,sq_nonneg (A-1)]
  have hIm (η : ℝ) (hη : η ∈ Ioc 0 H) : 1/A ≤ (freeStieltjes u s E η).im ∧
      (freeStieltjes u s E η).im ≤ A := by
    have h := hC'.2.2 E η ⟨hE,hη.1,hη.1.le,hη.2⟩
    exact ⟨h.1,h.2.1⟩
  obtain ⟨hLow,hHigh⟩ := freeDensity_bounds_of_positive_height hnPos u hC'.1 hH E (1/A) A hIm
  refine ⟨hLow,hHigh,?_⟩
  intro η hη
  have hEh : E ∈ Icc (E₀-(1-(1/2))*r) (E₀+(1-(1/2))*r) := by
    simpa only [show (1-1/2 : ℝ)*r = r/2 by ring] using hE
  have hηh : η ≤ 1-(1/2)*r := hη.2.trans (hHhalf.trans (by linarith))
  have hSum := (hregAll n hn₀ hnPos u E₀ r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ E η
    ⟨hEh,hη.1,hη.1.le,hηh⟩).2.1
  exact (freeStieltjes_norm_le_sum_comparisonDenominator hnPos u hC'.1.le hη.1).trans hSum

/-- On an interval where the free density is at least `c`, its exact
classical rank distribution increases at least by `c` times the length. -/
theorem mul_sub_le_freeBranchCDF_sub_of_freeDensity_le {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 < s) {a b c : ℝ} (hab : a ≤ b)
    (hbound : ∀ E ∈ Icc a b, c ≤ freeDensity u s E) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    c*(b-a) ≤ freeBranchCDF (eigenvalue u) hs (b : ℂ) - freeBranchCDF (eigenvalue u) hs (a : ℂ) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [freeBranchCDF_sub_eq_integral_freeDensity hn u hs]
  have hf := (finiteEmpirical_subordinationBoundary n u s hn hs).2.1
  have hconst : IntervalIntegrable (fun _ : ℝ => c) volume a b :=
    continuous_const.intervalIntegrable a b
  have hDensity : IntervalIntegrable (freeDensity u s) volume a b :=
    hf.intervalIntegrable a b
  have h := intervalIntegral.integral_mono_on hab hconst hDensity hbound
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

end LevyProbe
