module

public import Gaussian.FreeSpectralCDF
public import Gaussian.InterpolationSymmetricCutoff

/-! The original deformed center has a quantitative number of native labels on both sides. -/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators

namespace LevyProbe

/-- The finite free CDF lies between its far-left and far-right values. -/
theorem freeBranchCDF_real_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    freeBranchCDF v ht (E:ℂ) ∈ Icc (0:ℝ) 1 := by
  let N := ∑ i, |v i|
  have hN (i : ι) : |v i| ≤ N :=
    Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
  let B := N+|E|+2*Real.sqrt t+1
  have hL : -B ≤ E := by
    have h₁ := neg_le_abs E
    have h₂ : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]
    linarith only [h₁,h₂,Real.sqrt_nonneg t]
  have hR : E ≤ B := by
    have h₁ := le_abs_self E
    have h₂ : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]
    linarith only [h₁,h₂,Real.sqrt_nonneg t]
  have hLeft : freeBranchCDF v ht ((-B:ℝ):ℂ) = 0 :=
    freeBranchCDF_eq_zero_of_far_left v ht (-B) (fun i => by
      have h := (neg_le_abs (v i)).trans (hN i)
      dsimp [B]
      linarith only [h,abs_nonneg E])
  have hRight : freeBranchCDF v ht (B:ℂ) = 1 :=
    freeBranchCDF_eq_one_of_far_right v ht B (fun i => by
      have h := (le_abs_self (v i)).trans (hN i)
      dsimp [B]
      linarith only [h,abs_nonneg E])
  exact ⟨hLeft ▸ monotone_freeBranchCDF v ht hL,hRight ▸ monotone_freeBranchCDF v ht hR⟩

/-- A lower bulk density on the two sides of the fixed quantile keeps
its exact cumulative label away from the two ends by the integrated mass. -/
theorem density_mul_radius_le_nativeRank_margins {N p i r c : ℝ} (hN : 0 < N)
    (hr : 0 ≤ r) {F ρ : ℝ → ℝ} (hF : ∀ e ∈ Icc (-r) r, F e ∈ Icc (0:ℝ) 1)
    (hDeriv : ∀ e ∈ Icc (-r) r, HasDerivAt F (ρ e) e ∧ c ≤ ρ e)
    (hRank : F 0 = (i+p)/N) :
    c*N*r ≤ i+p ∧ c*N*r ≤ N-i-p := by
  have hLo : -r ∈ Icc (-r) r := ⟨le_rfl,(neg_nonpos.2 hr).trans hr⟩
  have hHi : r ∈ Icc (-r) r := ⟨hLo.2,le_rfl⟩
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.2 hr,hr⟩
  have hFdiff : DifferentiableOn ℝ F (interior (Icc (-r) r)) :=
    fun e he => (hDeriv e (interior_subset he)).1.differentiableAt.differentiableWithinAt
  have hCont : ContinuousOn F (Icc (-r) r) :=
    fun e he => (hDeriv e he).1.continuousAt.continuousWithinAt
  have hSlope := (convex_Icc (-r) r).mul_sub_le_image_sub_of_le_deriv hCont hFdiff
    (fun e he => by rw [(hDeriv e (interior_subset he)).1.deriv]; exact (hDeriv e (interior_subset he)).2)
  have hL : c*r ≤ F 0 := by linarith only [hSlope (-r) hLo 0 h0 h0.1,(hF (-r) hLo).1]
  have hU : c*r ≤ 1-F 0 := by linarith only [hSlope 0 h0 r hHi hr,(hF r hHi).2]
  rw [hRank] at hL hU
  have hL' := (le_div_iff₀ hN).1 hL
  have hU' : c*r ≤ (N-i-p)/N := by convert hU using 1; field_simp; ring
  have hU'' := (le_div_iff₀ hN).1 hU'
  exact ⟨by simpa only [mul_assoc,mul_comm r N] using hL',
    by simpa only [mul_assoc,mul_comm r N] using hU''⟩

end LevyProbe
