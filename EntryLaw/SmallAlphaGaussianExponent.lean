module

public import EntryLaw.SmallAlphaGaussianPositivity
public import EntryLaw.StableCavityAngularMean
public import Limiting.AngularProfileExtension

/-! Identification of the normalized Gaussian-marked profile with its original Laplace exponent. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- Homogeneous reconstruction of the normalized Gaussian coefficient sum. -/
theorem angularProfileHomogeneousExtension_normalizedGaussianAngularProfilePair
    {ι : Type*} [Fintype ι] {α r : ℝ} (hα : 0 < α) (hβ₁ : α/2 < 1) (hr : 0 < r)
    (hs : 0 < r+α/2-1) (n : ℕ) (A : ι → AngularHalfPlane) (g : ι → ℝ) {u : ℂ}
    (hre : 0 ≤ u.re) (him : 0 ≤ u.im) (hu : 0 < u.re+u.im) :
    angularProfileHomogeneousExtension (α/2) (normalizedGaussianAngularProfilePair hα hβ₁ hr hs n A g) u =
      stableRowGaussianArgument α (stableScale α) n (fun j => angularPairing (A j : ℂ) u) g := by
  let Z := normalizedGaussianAngularProfilePair hα hβ₁ hr hs n A g
  let a := normalizeAngularProfileDirection u
  let β := α/2
  let S := u.re+u.im
  have hZ : Z.1 a = stableRowGaussianArgument α (stableScale α) n
      (fun j => angularPairing (A j : ℂ) (normalizedAngularDirection a)) g :=
    angularProfileValueEval_normalizedGaussianAngularProfilePair hα hβ₁ hr hs n A g a
  unfold angularProfileHomogeneousExtension
  rw [ite_eq_left ⟨hre,him,hu⟩]
  change ((S^β : ℝ) : ℂ)*Z.1 a = _
  rw [hZ]
  conv_rhs => rw [eq_scale_normalizeAngularProfileDirection hre him hu]
  exact (stableRowGaussianArgument_pair_scale α (stableScale α) n (fun j => (A j : ℂ)) g hu.le
    (normalizedAngularDirection a)).symm

/-- The full homogeneous extension of the weighted Gaussian profile is the
stable-row exponent on the quadrant used by the transforms. -/
theorem angularProfileHomogeneousExtension_gaussianAngularMinorProfile {α s : ℝ}
    (hα : α ∈ Ioo 0 2) (hs : 0 < s) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (x : UpperEntries n) (g : {j : Fin n // j ≠ i} → ℝ) {u : ℂ}
    (hre : 0 ≤ u.re) (him : 0 ≤ u.im) (hu : 0 < u.re+u.im) :
    angularProfileHomogeneousExtension (α/2) (gaussianAngularMinorProfile hα hs x i E η hη g) u =
      stableRowGaussianArgument α (stableScale α) n
        (fun j => angularPairing (frozenStableCavityCoefficient i (zeroSites x {i}) E η j) u) g := by
  unfold gaussianAngularMinorProfile
  exact angularProfileHomogeneousExtension_normalizedGaussianAngularProfilePair hα.1
    (by linarith [hα.2]) (by linarith [hα.2]) (by linarith) n _ g hre him hu

/-- Everywhere nonnegative real part on the normalized segment, including
when every Gaussian mark vanishes. -/
theorem gaussianAngularMinorProfile_re_nonneg {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (x : UpperEntries n) (g : {j : Fin n // j ≠ i} → ℝ) (a : AngularSegment) :
    0 ≤ ((gaussianAngularMinorProfile hα hs x i E η hη g).1 a).re := by
  change 0 ≤ (angularProfileValueEval a (gaussianAngularMinorProfile hα hs x i E η hη g)).re
  rw [gaussianAngularMinorProfile,angularProfileValueEval_normalizedGaussianAngularProfilePair]
  apply re_nonneg_stableRowGaussianArgument hα.1 hα.2 (stableScale_pos hα)
  intro j
  rw [re_angularPairing_normalizedAngularDirection]
  exact (rotatedDiagonalResolvent (zeroSites x {i}) j E η hη).property

/-- The Gaussian profile always lies in the closed weighted derivative graph. -/
theorem gaussianAngularMinorProfile_mem_graph {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : s ∈ Ioo 0 (α/2)) {n : ℕ} (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (x : UpperEntries n) (g : {j : Fin n // j ≠ i} → ℝ) :
    gaussianAngularMinorProfile hα hs.1 x i E η hη g ∈ angularWeightedGraphSpace
      (show 1-α/2+s < 1 by linarith [hs.2]) := by
  let r := 1-α/2+s
  have hr : 0 < r := by dsimp only [r]; linarith [hα.2,hs.1]
  have hr₁ : r < 1 := by dsimp only [r]; linarith [hs.2]
  have hS : 0 < r+α/2-1 := by dsimp only [r]; linarith [hs.1]
  unfold gaussianAngularMinorProfile normalizedGaussianAngularProfilePair
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  exact angularWeightedProfilePair_mem_graph (half_pos hα.1) (by linarith [hα.2]) hr hr₁ hS _

end LevyProbe
