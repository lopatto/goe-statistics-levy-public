module

public import Gaussian.FreeCDFAffine
public import Gaussian.FreeSpectralCDF
import Mathlib.Algebra.Order.GroupWithZero.OrderIso

/-! Positive affine transport of the finite free-convolution quantiles. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: the transformed classical location is the
same affine image as the transformed particle. The upper endpoint level is
included, so the statement also covers the even-size rank convention. -/
theorem sInf_freeDensityMassThreshold_scale_centeredDiagonalEntries {n : ℕ}
    (hn : 0 < n) (x : UpperEntries n) {a s p : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hp : 0 < p) (hp₁ : p ≤ 1) (b : ℝ) :
    sInf {E : ℝ | p ≤ ∫ u in Iic E, freeDensity (a • centeredDiagonalEntries b x) (a^2*s) u} =
      a*(sInf {E : ℝ | p ≤ ∫ u in Iic E, freeDensity x s u}-b) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let F (E : ℝ) := ∫ u in Iic E, freeDensity x s u
  let G (E : ℝ) := ∫ u in Iic E, freeDensity (a • centeredDiagonalEntries b x) (a^2*s) u
  let S := {E : ℝ | p ≤ F E}
  let φ : ℝ ≃o ℝ := (OrderIso.addRight (-b)).trans (OrderIso.mulLeft₀ a ha)
  have hφ (E : ℝ) : φ E = a*(E-b) := by simp [φ, sub_eq_add_neg]
  have hMass (E : ℝ) : G (φ E) = F E := by
    rw [hφ]
    exact integral_Iic_freeDensity_scale_centeredDiagonalEntries hn x ha hs b E
  let M := ∑ i : Fin n, |eigenvalue x i|
  let left := -M-2*Real.sqrt s-1
  let right := M+2*Real.sqrt s+1
  have hM (i : Fin n) : |eigenvalue x i| ≤ M :=
    Finset.single_le_sum (f := fun j => |eigenvalue x j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hL : F left = 0 := by
    dsimp only [F]
    rw [← freeBranchCDF_eq_integral_Iic_freeDensity hn x hs]
    apply freeBranchCDF_eq_zero_of_far_left
    intro i
    dsimp only [left]
    linarith only [hM i, neg_le_abs (eigenvalue x i)]
  have hR : F right = 1 := by
    dsimp only [F]
    rw [← freeBranchCDF_eq_integral_Iic_freeDensity hn x hs]
    apply freeBranchCDF_eq_one_of_far_right
    intro i
    dsimp only [right]
    linarith only [hM i, le_abs_self (eigenvalue x i)]
  have hMono : Monotone F := by
    dsimp only [F]
    simp_rw [← freeBranchCDF_eq_integral_Iic_freeDensity hn x hs]
    exact monotone_freeBranchCDF (eigenvalue x) hs
  have hBelow : BddBelow S := by
    refine ⟨left, fun E hE => ?_⟩
    by_contra! h
    have he : p ≤ F E := hE
    exact (not_le_of_gt hp) (he.trans ((hMono h.le).trans_eq hL))
  have hNonempty : S.Nonempty := ⟨right, by change p ≤ F right; rw [hR]; exact hp₁⟩
  have hSet : {E : ℝ | p ≤ G E} = φ '' S := by
    ext E
    obtain ⟨e, rfl⟩ := φ.surjective E
    constructor
    · intro he
      exact ⟨e, by change p ≤ F e; rw [← hMass]; exact he, rfl⟩
    · rintro ⟨u, hu, huEq⟩
      have he : u = e := φ.injective huEq
      subst u
      change p ≤ G (φ e)
      rw [hMass]
      exact hu
  change sInf {E : ℝ | p ≤ G E} = a*(sInf S-b)
  calc
    _ = φ (sInf S) := by rw [hSet, ← φ.map_csInf' hNonempty hBelow]
    _ = _ := hφ _

end LevyProbe
