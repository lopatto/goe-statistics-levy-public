module

public import Gaussian.ClassicalQuantileInverse
public import Gaussian.AffineSpectralMeasure
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Derivatives and spacing of the convex interpolation of two classical rank paths. -/

@[expose] public section

noncomputable section

open Filter Set

namespace LevyProbe

/-- The classical quantile evaluated at a real label with a finite-rank offset. -/
def classicalSpectralLabel (F : ℝ → ℝ) (N p label : ℝ) : ℝ :=
  classicalSpectralLocation F ((label+p)/N)

theorem hasDerivAt_affineSpectralPosition_of_hasDerivAt {f g : ℝ → ℝ} {x df dg a : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (affineSpectralPosition f (fun y => g y-f y) a)
      ((1-a)*df+a*dg) x := by
  have h := hf.add ((hg.sub hf).const_mul a)
  have he : df+a*(dg-df) = (1-a)*df+a*dg := by ring
  have hfun : (f+fun y => a*(g-f) y) =
      affineSpectralPosition f (fun y => g y-f y) a := by
    funext y
    rfl
  rw [hfun,he] at h
  exact h

/-- Both input quantile derivatives enter the interpolated label spacing
with their reciprocal physical densities and the same rank normalization. -/
theorem hasDerivAt_affineClassicalSpectralLabel {F G : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hMF : Monotone F) (hMG : Monotone G)
    {u₀ u₁ v₀ v₁ x y ℓ r₀ r₁ N p a : ℝ}
    (hSF : StrictMonoOn F (Ioo u₀ u₁)) (hSG : StrictMonoOn G (Ioo v₀ v₁))
    (hx : x ∈ Ioo u₀ u₁) (hy : y ∈ Ioo v₀ v₁)
    (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0)
    (hDF : HasDerivAt F r₀ x) (hDG : HasDerivAt G r₁ y)
    (hRF : F x = (ℓ+p)/N) (hRG : G y = (ℓ+p)/N) :
    HasDerivAt (affineSpectralPosition (classicalSpectralLabel F N p)
      (fun v => classicalSpectralLabel G N p v-classicalSpectralLabel F N p v) a)
      ((1-a)*(N*r₀)⁻¹+a*(N*r₁)⁻¹) ℓ := by
  exact hasDerivAt_affineSpectralPosition_of_hasDerivAt
    (hasDerivAt_classicalSpectralLocation_label hF hMF hSF hx hr₀ hDF hRF)
    (hasDerivAt_classicalSpectralLocation_label hG hMG hSG hy hr₁ hDG hRG)

/-- Uniform lower and upper derivative bounds on the two input labels
give the same bounds for every convex interpolation parameter. -/
theorem affineSpectralPosition_biLipschitz_of_derivative_bounds
    {f g df dg : ℝ → ℝ} {lo hi a l L : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hl : 0 < l)
    (hf : ∀ x ∈ Icc lo hi, HasDerivAt f (df x) x)
    (hg : ∀ x ∈ Icc lo hi, HasDerivAt g (dg x) x)
    (hdf : ∀ x ∈ Icc lo hi, df x ∈ Icc l L)
    (hdg : ∀ x ∈ Icc lo hi, dg x ∈ Icc l L) :
    let ψ := affineSpectralPosition f (fun y => g y-f y) a
    ContinuousOn ψ (Icc lo hi) ∧ StrictMonoOn ψ (Icc lo hi) ∧
      (∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi,
        l*|x-y| ≤ |ψ x-ψ y| ∧ |ψ x-ψ y| ≤ L*|x-y|) := by
  intro ψ
  let d := fun x => (1-a)*df x+a*dg x
  have hDer (x : ℝ) (hx : x ∈ Icc lo hi) : HasDerivAt ψ (d x) x :=
    hasDerivAt_affineSpectralPosition_of_hasDerivAt (hf x hx) (hg x hx)
  have hBox (x : ℝ) (hx : x ∈ Icc lo hi) : d x ∈ Icc l L := by
    have hA : 0 ≤ 1-a := sub_nonneg.mpr ha₁
    have hF := hdf x hx
    have hG := hdg x hx
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hF.1 hA
      have h2 := mul_le_mul_of_nonneg_left hG.1 ha₀
      unfold d
      linarith only [h1,h2]
    · have h1 := mul_le_mul_of_nonneg_left hF.2 hA
      have h2 := mul_le_mul_of_nonneg_left hG.2 ha₀
      unfold d
      linarith only [h1,h2]
  have hCont : ContinuousOn ψ (Icc lo hi) :=
    fun x hx => (hDer x hx).continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ ψ (interior (Icc lo hi)) :=
    fun x hx => (hDer x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hInc (x : ℝ) (hx : x ∈ Icc lo hi) (y : ℝ) (hy : y ∈ Icc lo hi) (hxy : x ≤ y) :
      l*(y-x) ≤ ψ y-ψ x := by
    apply (convex_Icc lo hi).mul_sub_le_image_sub_of_le_deriv hCont hDiff ?_ x hx y hy hxy
    intro z hz
    rw [(hDer z (interior_subset hz)).deriv]
    exact (hBox z (interior_subset hz)).1
  have hStrict : StrictMonoOn ψ (Icc lo hi) := by
    intro x hx y hy hxy
    exact sub_pos.mp ((mul_pos hl (sub_pos.mpr hxy)).trans_le (hInc x hx y hy hxy.le))
  refine ⟨hCont,hStrict,?_⟩
  intro x hx y hy
  have hNorm (z : ℝ) (hz : z ∈ Icc lo hi) : ‖d z‖ ≤ L := by
    rw [Real.norm_eq_abs,abs_of_pos (hl.trans_le (hBox z hz).1)]
    exact (hBox z hz).2
  have hHigh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hDer z hz).hasDerivWithinAt) hNorm (convex_Icc lo hi) hy hx
  refine ⟨?_,by simpa only [Real.norm_eq_abs] using hHigh⟩
  rcases le_total x y with he | he
  · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr he),abs_sub_comm (ψ x) (ψ y),
      abs_of_nonneg (sub_nonneg.mpr (hStrict.monotoneOn hx hy he))]
    exact hInc x hx y hy he
  · rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg (sub_nonneg.mpr (hStrict.monotoneOn hy hx he))]
    exact hInc y hy x hx he

end LevyProbe
