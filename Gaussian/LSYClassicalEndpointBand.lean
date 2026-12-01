module

public import Gaussian.QuantileInputDensityBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A local density interval determines the actual fixed-energy support ranks. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Integrating the local density and inverting the true cumulative gives
an exact label window, with spacing on both sides of the chosen energy. -/
theorem lsy_classical_label_band_of_density
    {F ρ : ℝ → ℝ} (hF : Continuous F) (hM : Monotone F)
    {N p center E R c D : ℝ} (hN : 0 < N) (hR : 0 < R) (hc : 0 < c) (hD : 0 < D)
    (hRank : F E = (center+p)/N)
    (hDensity : ∀ e ∈ Icc (E-R) (E+R), HasDerivAt F (ρ e) e ∧ ρ e ∈ Icc c D) :
    let width := N*c*(R/2)
    let q := classicalSpectralLabel F N p
    q center = E ∧
    (∀ i : ℝ, |i-center| < width → q i ∈ Ioo (E-R/2) (E+R/2) ∧ F (q i) = (i+p)/N) ∧
    (∀ i j : ℝ, |i-center| < width → |j-center| < width → i ≤ j →
      (j-i)/(N*D) ≤ q j-q i ∧ q j-q i ≤ (j-i)/(N*c)) := by
  intro width q
  let I := Icc (E-R) (E+R)
  let J := Ioo (E-R) (E+R)
  have hDiff : DifferentiableOn ℝ F (interior I) := fun x hx =>
    (hDensity _ (interior_subset hx)).1.differentiableAt.differentiableWithinAt
  have hSlopeLow := (convex_Icc (E-R) (E+R)).mul_sub_le_image_sub_of_le_deriv
    hF.continuousOn hDiff (fun x hx => by
      rw [(hDensity _ (interior_subset hx)).1.deriv]
      exact (hDensity _ (interior_subset hx)).2.1)
  have hSlopeHigh := (convex_Icc (E-R) (E+R)).image_sub_le_mul_sub_of_deriv_le
    hF.continuousOn hDiff (fun x hx => by
      rw [(hDensity _ (interior_subset hx)).1.deriv]
      exact (hDensity _ (interior_subset hx)).2.2)
  have hStrict : StrictMonoOn F J := by
    intro x hx y hy hxy
    have hSlope := hSlopeLow x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy) hxy.le
    exact sub_pos.mp ((mul_pos hc (sub_pos.mpr hxy)).trans_le hSlope)
  have hInside (x : ℝ) (hx : x ∈ Icc (E-R/2) (E+R/2)) : x ∈ J :=
    ⟨by linarith only [hx.1,hR],by linarith only [hx.2,hR]⟩
  have hL : E-R/2 ∈ J := hInside _ ⟨le_rfl,by linarith only [hR]⟩
  have hU : E+R/2 ∈ J := hInside _ ⟨by linarith only [hR],le_rfl⟩
  have hE : E ∈ J := ⟨sub_lt_self _ hR,lt_add_of_pos_right _ hR⟩
  have hBLeft : c*(R/2) ≤ F E-F (E-R/2) := by
    have h := hSlopeLow _ (Ioo_subset_Icc_self hL) _ (Ioo_subset_Icc_self hE) (by linarith only [hR])
    rwa [show E-(E-R/2) = R/2 by ring] at h
  have hBRight : c*(R/2) ≤ F (E+R/2)-F E := by
    simpa only [add_sub_cancel_left] using hSlopeLow _ (Ioo_subset_Icc_self hE)
      _ (Ioo_subset_Icc_self hU) (by linarith only [hR])
  have hStart : q center = E := by
    unfold q classicalSpectralLabel
    rw [← hRank]
    exact classicalSpectralLocation_cdf_of_strictMonoOn hM hStrict hE
  have hLocal (i : ℝ) (hi : |i-center| < width) :
      q i ∈ Ioo (E-R/2) (E+R/2) ∧ F (q i) = (i+p)/N := by
    have hRiff : (i+p)/N-F E = (i-center)/N := by rw [hRank,← sub_div]; congr 1; ring
    have hBound : |(i+p)/N-F E| < c*(R/2) := by
      rw [hRiff,abs_div,abs_of_pos hN]
      exact (div_lt_iff₀ hN).2 (hi.trans_eq (by unfold width; ring))
    have hB := abs_lt.mp hBound
    exact classicalSpectralLabel_mem_Ioo_of_rank_window hF hM hStrict hL hU
      ⟨by linarith only [hB.1,hBLeft],by linarith only [hB.2,hBRight]⟩
  refine ⟨hStart,hLocal,?_⟩
  intro i j hi hj hij
  obtain ⟨hiMem,hiRank⟩ := hLocal i hi
  obtain ⟨hjMem,hjRank⟩ := hLocal j hj
  have hi' : q i ∈ J := hInside _ (Ioo_subset_Icc_self hiMem)
  have hj' : q j ∈ J := hInside _ (Ioo_subset_Icc_self hjMem)
  have hOrder : q i ≤ q j := by
    by_contra! hNot
    have h := hStrict hj' hi' hNot
    rw [hiRank,hjRank] at h
    have hrank : (i+p)/N ≤ (j+p)/N := div_le_div_of_nonneg_right (by linarith only [hij]) hN.le
    exact (not_lt_of_ge hrank) h
  have hEq : F (q j)-F (q i) = (j-i)/N := by rw [hiRank,hjRank,← sub_div]; congr 1; ring
  have hLow := hSlopeLow _ (Ioo_subset_Icc_self hi') _ (Ioo_subset_Icc_self hj') hOrder
  have hHigh := hSlopeHigh _ (Ioo_subset_Icc_self hi') _ (Ioo_subset_Icc_self hj') hOrder
  rw [hEq] at hLow hHigh
  rw [show (j-i)/(N*D) = ((j-i)/N)/D by rw [div_div],
    show (j-i)/(N*c) = ((j-i)/N)/c by rw [div_div]]
  exact ⟨(div_le_iff₀ hD).2 (by simpa only [mul_comm D] using hHigh),
    (le_div_iff₀ hc).2 (by simpa only [mul_comm c] using hLow)⟩

end LevyProbe
