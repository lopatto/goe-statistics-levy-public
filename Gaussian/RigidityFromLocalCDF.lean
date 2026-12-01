module

public import Gaussian.ClassicalQuantileRigidity
public import Gaussian.NativeFreeDensityBounds

/-! Quantile bracketing from a local cumulative distribution estimate. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- The rank can be bracketed even when only the empirical particle is
known to lie in the bulk window. Two nearby CDF comparisons and the
deterministic mass lower bound suffice, including in the presence of ties. -/
theorem abs_eigenvalue_sub_classicalLocation_le_of_local_cdf
    {n : ℕ} {v : Fin n → ℝ} (hv : Monotone v) (i : Fin n)
    {F : ℝ → ℝ} (hF : Monotone F) {p a c r : ℝ}
    (hp : p ∈ Icc ((i : ℝ)/(n : ℝ)) (((i : ℝ)+1)/(n : ℝ))) (hr : 0 < r)
    (ha : a < c*r/2)
    (hgrow : ∀ x ∈ Icc (v i-r) (v i+r), ∀ y ∈ Icc (v i-r) (v i+r),
      x ≤ y → c*(y-x) ≤ F y-F x)
    (hclose : ∀ E ∈ Icc (v i-r) (v i+r), |empiricalSpectralCDF v E-F E| ≤ a) :
    |v i-classicalSpectralLocation F p| ≤ r := by
  have hpoint : v i ∈ Icc (v i-r) (v i+r) := ⟨by linarith,by linarith⟩
  have hleft : v i-r ∈ Icc (v i-r) (v i+r) := ⟨le_rfl,by linarith⟩
  have hright : v i+r ∈ Icc (v i-r) (v i+r) := ⟨by linarith,le_rfl⟩
  have hmid : v i-r/2 ∈ Icc (v i-r) (v i+r) := ⟨by linarith,by linarith⟩
  have hUpper : F (v i-r) < p := by
    have hCDF := empiricalSpectralCDF_le_rank_div hv i (by linarith : v i-r/2 < v i)
    have hFgrow := hgrow _ hleft _ hmid hmid.1
    have hgrow' : c*r/2 ≤ F (v i-r/2)-F (v i-r) := by
      convert hFgrow using 1
      ring
    linarith only [hCDF,hgrow',(abs_le.mp (hclose _ hmid)).1,hp.1,ha]
  have hLower : p ≤ F (v i+r) := by
    have hCDF := rank_add_one_div_le_empiricalSpectralCDF hv i le_rfl
    have hFgrow := hgrow _ hpoint _ hright hpoint.2
    have hgrow' : c*r ≤ F (v i+r)-F (v i) := by
      convert hFgrow using 1
      ring
    have ha₀ : 0 ≤ a := (abs_nonneg _).trans (hclose _ hpoint)
    linarith only [hCDF,hgrow',(abs_le.mp (hclose _ hpoint)).2,hp.2,ha,ha₀]
  let S : Set ℝ := {E | p ≤ F E}
  have hS : S.Nonempty := ⟨v i+r,hLower⟩
  have hL : ∀ e ∈ S, v i-r ≤ e := by
    intro e he
    by_contra! h
    have he' : p ≤ F e := he
    exact (not_le_of_gt hUpper) (he'.trans (hF h.le))
  have hBdd : BddBelow S := ⟨v i-r,hL⟩
  have hγ₁ : v i-r ≤ classicalSpectralLocation F p := le_csInf hS hL
  have hγ₂ : classicalSpectralLocation F p ≤ v i+r := csInf_le hBdd hLower
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- LSY v4 Theorem 2.7, deterministic rank step on the actual spectrum.
The rank offset can be one or one half and the density is the exact
boundary density of `mgi`. -/
theorem abs_ascendingGOEEigenvalue_sub_freeLocation_le_of_bulkCDF
    {n : ℕ} (hn : 0 < n) (u x : UpperEntries n) {s : ℝ} (hs : 0 < s) (i : Fin n)
    {a c r α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hr : 0 < r) (ha : a < c*r/2)
    (hDensity : ∀ E ∈ Icc (ascendingGOEEigenvalue x i-r) (ascendingGOEEigenvalue x i+r),
      c ≤ freeDensity u s E)
    (hClose : letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      ∀ E ∈ Icc (ascendingGOEEigenvalue x i-r) (ascendingGOEEigenvalue x i+r),
        |empiricalSpectralCDF (ascendingGOEEigenvalue x) E-
          freeBranchCDF (eigenvalue u) hs (E : ℂ)| ≤ a) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    |ascendingGOEEigenvalue x i-classicalSpectralLocation
      (fun E : ℝ => freeBranchCDF (eigenvalue u) hs (E : ℂ)) (((i : ℝ)+α)/(n : ℝ))| ≤ r := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine abs_eigenvalue_sub_classicalLocation_le_of_local_cdf (ascendingGOEEigenvalue_mono x) i
    (monotone_freeBranchCDF (eigenvalue u) hs)
    (classicalSpectralRank_mem_cell i α hα₀ hα₁) hr ha ?_ hClose
  intro a' ha' b' hb' hab
  exact mul_sub_le_freeBranchCDF_sub_of_freeDensity_le hn u hs hab
    (fun e he => hDensity e ⟨ha'.1.trans he.1,he.2.trans hb'.2⟩)

end LevyProbe
