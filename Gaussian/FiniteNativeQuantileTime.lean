module

public import Gaussian.FiniteEmpiricalFreeCDFBridge
public import Gaussian.FiniteFreeRealTimeContinuity
public import Gaussian.NativeInitialRankBracketing
import Gaussian.SpectralMeasureQuantileTime

/-! The actual finite native classical locations have the characteristic velocity in the bulk. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

theorem im_finiteFreeRealStieltjes_div_pi_eq_freeDensity {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    (finiteFreeRealStieltjes (eigenvalue u) s E).im/Real.pi = freeDensity u s E := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [finiteFreeRealStieltjes,finiteFreeRealBranch_of_pos _ hs]
  exact im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn u hs E

/-- LSY (3.73), the exact identity: at a fixed full cumulative rank,
the time derivative is minus the real physical Stieltjes transform. -/
theorem hasDerivWithinAt_freeClassicalLocation_time {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) (i : Fin n) {S : Set ℝ} {s lo hi : ℝ} (hs : s ∈ S)
    (hTimes : ∀ b ∈ S, 0 < b) (hWindow : ∀ b ∈ S, freeClassicalLocation u b i ∈ Ioo lo hi)
    (hDensity : ∀ b ∈ S, ∀ e ∈ Ioo lo hi, 0 < freeDensity u b e) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    HasDerivWithinAt (fun b => freeClassicalLocation u b i)
      (-(finiteFreeRealStieltjes (eigenvalue u) s (freeClassicalLocation u s i)).re) S s := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : NeZero n := ⟨hn.ne'⟩
  let v := eigenvalue u
  let m := finiteFreeRealStieltjes v
  have hCont : ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (S ×ˢ Ioo lo hi) := by
    intro p hp
    exact (continuousAt_finiteFreeRealStieltjes v (hTimes p.1 hp.1)).continuousWithinAt
  apply hasDerivWithinAt_spectralMeasureFreeCDFAt_quantile_time
    (empiricalSpectralMeasure u) hs hTimes hWindow hCont
  · intro b hb e he
    have hb₀ := hTimes b hb
    have hIm : 0 < (m b e).im := by
      have h := im_finiteFreeRealStieltjes_div_pi_eq_freeDensity hn u hb₀ e
      exact (div_pos_iff_of_pos_right Real.pi_pos).mp (h.trans_gt (hDensity b hb e he))
    refine ⟨hIm,?_⟩
    have hChar : freeBranchPoint v hb₀ (e : ℂ)-(b : ℂ)*m b e = (e : ℂ) := by
      unfold m finiteFreeRealStieltjes
      rw [finiteFreeRealBranch_of_pos v hb₀]
      exact characteristic_freeBranchPoint v hb₀ (by rw [Complex.ofReal_im])
    have hW := sub_eq_iff_eq_add.mp hChar
    rw [← hW,spectralMeasureStieltjes_empiricalSpectralMeasure]
    exact congr_arg (stieltjesVector v) (finiteFreeRealBranch_of_pos v hb₀ e)
  · intro b hb
    have hF (r : ℝ) (hr : r ∈ S) : spectralMeasureFreeCDFAt (empiricalSpectralMeasure u) r
        (freeClassicalLocation u r i : ℂ) (m r (freeClassicalLocation u r i)) =
        ((i : ℝ)+(if Even n then 1 else 1/2))/(n : ℝ) := by
      unfold m finiteFreeRealStieltjes
      rw [finiteFreeRealBranch_of_pos v (hTimes r hr)]
      exact (spectralMeasureFreeCDFAt_empiricalSpectralMeasure_eq_freeBranchCDF u (hTimes r hr)
        (by rw [Complex.ofReal_im])).trans (freeBranchCDF_freeClassicalLocation hn u (hTimes r hr) i)
    exact (hF b hb).trans (hF s hs).symm

end LevyProbe
