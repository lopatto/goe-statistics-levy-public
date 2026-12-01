module

public import Gaussian.FreeQuantileDisplacement
public import Gaussian.FreeCDFSpectralSymmetry
public import Gaussian.NativeInteriorRigidity

/-! Bulk rigidity localized by the deterministic initial particle, as in LSY v4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The LSY rank convention gives a free classical location within
twice the square root of the variance time of the corresponding start. -/
theorem abs_freeClassicalLocation_sub_initial_le_two_sqrt {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 < s) (i : Fin n) :
    |freeClassicalLocation u s i-ascendingGOEEigenvalue u i| ≤ 2*Real.sqrt s := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let α := if Even n then (1 : ℝ) else 1/2
  have hα : 0 < α := by unfold α; split <;> norm_num
  have hα' : α ≤ 1 := by unfold α; split <;> norm_num
  have h := abs_classicalSpectralLocation_freeBranchCDF_sub_le_two_sqrt
    (ascendingGOEEigenvalue_mono u) i hs hα hα'
  have hF : (fun E : ℝ => freeBranchCDF (ascendingGOEEigenvalue u) hs (E : ℂ)) =
      (fun E : ℝ => ∫ b in Iic E, freeDensity u s b) := by
    funext E
    rw [freeBranchCDF_ascendingGOEEigenvalue_eq_eigenvalue u hs (by simp),
      freeBranchCDF_eq_integral_Iic_freeDensity hn u hs]
  rw [hF] at h
  exact h

/-- The cumulative function attains the specified LSY rank level at
the classical location, including the endpoint level one. -/
theorem freeBranchCDF_freeClassicalLocation {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 < s) (i : Fin n) :
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    freeBranchCDF (eigenvalue u) hs (freeClassicalLocation u s i : ℂ) =
      ((i : ℝ)+(if Even n then 1 else 1/2))/(n : ℝ) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let v := eigenvalue u
  let F := fun E : ℝ => freeBranchCDF v hs (E : ℂ)
  let α := if Even n then (1 : ℝ) else 1/2
  let p := ((i : ℝ)+α)/(n : ℝ)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα : 0 < α := by unfold α; split <;> norm_num
  have hα' : α ≤ 1 := by unfold α; split <;> norm_num
  have hi : (i : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hp₀ : 0 < p := div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα) hN
  have hp₁ : p ≤ 1 := (div_le_one hN).2 ((add_le_add (le_refl (i : ℝ)) hα').trans hi)
  have hF : Continuous F := (continuous_freeBranchCDF v hs).comp Complex.continuous_ofReal
  obtain ⟨lo,hlo⟩ := (Set.finite_range v).bddBelow
  obtain ⟨hi,hhi⟩ := (Set.finite_range v).bddAbove
  let a := lo-2*Real.sqrt s-1
  let b := hi+2*Real.sqrt s+1
  have ha : F a = 0 := freeBranchCDF_eq_zero_of_far_left v hs a fun j => by
    have h := hlo (Set.mem_range_self j)
    change lo ≤ v j at h
    unfold a
    linarith only [h]
  have hb : F b = 1 := freeBranchCDF_eq_one_of_far_right v hs b fun j => by
    have h := hhi (Set.mem_range_self j)
    change v j ≤ hi at h
    unfold b
    linarith only [h]
  have hγ : freeClassicalLocation u s i = classicalSpectralLocation F p := by
    have hc : F = (fun E => ∫ b in Iic E, freeDensity u s b) :=
      funext (freeBranchCDF_eq_integral_Iic_freeDensity hn u hs)
    rw [hc]
    rfl
  change F (freeClassicalLocation u s i) = p
  rw [hγ]
  exact cdf_classicalSpectralLocation hF (monotone_freeBranchCDF v hs)
    (ha.symm ▸ hp₀) (hb.symm ▸ hp₁)

/-- A local CDF comparison around the deterministic classical location
brackets the perturbed eigenvalue at the same rank. -/
theorem abs_ascendingGOEEigenvalue_sub_freeClassicalLocation_le_of_CDF
    {n : ℕ} (hn : 0 < n) (u x : UpperEntries n) {s : ℝ} (hs : 0 < s) (i : Fin n)
    {a c ρ : ℝ} (hρ : 0 < ρ) (ha : a < c*ρ)
    (hDensity : ∀ E ∈ Icc (freeClassicalLocation u s i-ρ) (freeClassicalLocation u s i+ρ),
      c ≤ freeDensity u s E)
    (hClose : letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      ∀ E ∈ Icc (freeClassicalLocation u s i-ρ) (freeClassicalLocation u s i+ρ),
        |empiricalSpectralCDF (ascendingGOEEigenvalue x) E-
          freeBranchCDF (eigenvalue u) hs (E : ℂ)| ≤ a) :
    |ascendingGOEEigenvalue x i-freeClassicalLocation u s i| ≤ ρ := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let F := fun E : ℝ => freeBranchCDF (eigenvalue u) hs (E : ℂ)
  let α := if Even n then (1 : ℝ) else 1/2
  let p := ((i : ℝ)+α)/(n : ℝ)
  let γ := freeClassicalLocation u s i
  have hα₀ : 0 ≤ α := by unfold α; split <;> norm_num
  have hα₁ : α ≤ 1 := by unfold α; split <;> norm_num
  have hγ : γ = classicalSpectralLocation F p := by
    have hc : F = (fun E => ∫ b in Iic E, freeDensity u s b) :=
       funext (freeBranchCDF_eq_integral_Iic_freeDensity hn u hs)
    rw [hc]
    rfl
  have hFγ : F γ = p := freeBranchCDF_freeClassicalLocation hn u hs i
  have hL : c*ρ ≤ F γ-F (γ-ρ) := by
    have h := mul_sub_le_freeBranchCDF_sub_of_freeDensity_le hn u hs
      (show γ-ρ ≤ γ by linarith only [hρ]) (fun E hE =>
        hDensity E ⟨hE.1,hE.2.trans (by linarith only [hρ])⟩)
    convert h using 1
    ring
  have hR : c*ρ ≤ F (γ+ρ)-F γ := by
    have h := mul_sub_le_freeBranchCDF_sub_of_freeDensity_le hn u hs
      (show γ ≤ γ+ρ by linarith only [hρ]) (fun E hE =>
        hDensity E ⟨(by linarith only [hρ,hE.1]),hE.2⟩)
    convert h using 1
    ring
  have hleft : γ-ρ ∈ Icc (γ-ρ) (γ+ρ) := ⟨le_rfl,by linarith only [hρ]⟩
  have hright : γ+ρ ∈ Icc (γ-ρ) (γ+ρ) := ⟨hleft.2,le_rfl⟩
  have hEstimate := abs_eigenvalue_sub_classicalLocation_le_of_cdf (ascendingGOEEigenvalue_mono x)
    i F (r := ρ) (a := a) (classicalSpectralRank_mem_cell i α hα₀ hα₁)
  rw [← hγ] at hEstimate
  exact hEstimate (by linarith only [hL,hFγ,ha]) (by linarith only [hR,hFγ,ha])
    (hClose _ hleft) (hClose _ hright)

end LevyProbe
