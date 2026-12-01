module

public import Gaussian.SpectralMeasureDerivative

/-! Resolvent identities for spectral measures with affine particle positions. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The positions interpolate affinely over a fixed measure space of labels. -/
def affineSpectralPosition {X : Type*} (base speed : X → ℝ) (a : ℝ) (x : X) : ℝ :=
  base x+a*speed x

/-- The resolvent at an affine position. -/
def affineSpectralKernel {X : Type*} (base speed : X → ℝ) (a : ℝ) (z : ℂ) (x : X) : ℂ :=
  spectralCauchyKernel z (affineSpectralPosition base speed a x)

theorem measurable_affineSpectralPosition {X : Type*} [MeasurableSpace X]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed) (a : ℝ) :
    Measurable (affineSpectralPosition base speed a) :=
  hBase.add (measurable_const.mul hSpeed)

theorem measurable_affineSpectralKernel {X : Type*} [MeasurableSpace X]
    {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    (a : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Measurable (affineSpectralKernel base speed a z) :=
  (continuous_spectralCauchyKernel hz).measurable.comp
    (measurable_affineSpectralPosition hBase hSpeed a)

theorem norm_affineSpectralKernel_le {X : Type*} (base speed : X → ℝ)
    (a : ℝ) {z : ℂ} (hz : 0 < z.im) (x : X) :
    ‖affineSpectralKernel base speed a z x‖ ≤ z.im⁻¹ :=
  norm_spectralCauchyKernel_le_inv_height hz _

theorem integrable_affineSpectralKernel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed) (a : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Integrable (affineSpectralKernel base speed a z) μ :=
  Integrable.of_bound (measurable_affineSpectralKernel hBase hSpeed a hz).aestronglyMeasurable
    z.im⁻¹ (ae_of_all _ (norm_affineSpectralKernel_le base speed a hz))

theorem spectralMeasureStieltjes_map_affine {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {base speed : X → ℝ} (hBase : Measurable base) (hSpeed : Measurable speed)
    (a : ℝ) {z : ℂ} (hz : 0 < z.im) :
    spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed a)) z =
      ∫ x, affineSpectralKernel base speed a z x ∂μ := by
  exact integral_map (measurable_affineSpectralPosition hBase hSpeed a).aemeasurable
    (continuous_spectralCauchyKernel hz).aestronglyMeasurable

theorem affineSpectralKernel_sub {X : Type*} (base speed : X → ℝ)
    (a b : ℝ) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (x : X) :
    affineSpectralKernel base speed a z x-affineSpectralKernel base speed b w x =
      (z-w-((a-b : ℝ):ℂ)*(speed x:ℂ))*
        (affineSpectralKernel base speed a z x*affineSpectralKernel base speed b w x) := by
  unfold affineSpectralKernel spectralCauchyKernel
  have hza := pole_sub_ne_zero_of_im_pos hz (affineSpectralPosition base speed a x)
  have hwb := pole_sub_ne_zero_of_im_pos hw (affineSpectralPosition base speed b x)
  field_simp [hza, hwb]
  unfold affineSpectralPosition
  push_cast
  ring

theorem integrable_affineSpectralKernel_product {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed) (a b : ℝ)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    Integrable (fun x => affineSpectralKernel base speed a z x*
      affineSpectralKernel base speed b w x) μ := by
  refine Integrable.of_bound ((measurable_affineSpectralKernel hBase hSpeed a hz).mul
    (measurable_affineSpectralKernel hBase hSpeed b hw)).aestronglyMeasurable
    (z.im⁻¹*w.im⁻¹) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_affineSpectralKernel_le base speed a hz x)
    (norm_affineSpectralKernel_le base speed b hw x) (norm_nonneg _) (inv_nonneg.mpr hz.le)

theorem integrable_affineSpectralKernel_weighted_product {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD : ∀ᵐ x ∂μ, |speed x| ≤ D) (a b : ℝ)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    Integrable (fun x => (speed x:ℂ)*(affineSpectralKernel base speed a z x*
      affineSpectralKernel base speed b w x)) μ := by
  refine Integrable.of_bound ((Complex.continuous_ofReal.measurable.comp hSpeed).mul
    ((measurable_affineSpectralKernel hBase hSpeed a hz).mul
      (measurable_affineSpectralKernel hBase hSpeed b hw))).aestronglyMeasurable
    (D*(z.im⁻¹*w.im⁻¹)) (hD.mono fun x hx => ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hx
    (mul_le_mul (norm_affineSpectralKernel_le base speed a hz x)
      (norm_affineSpectralKernel_le base speed b hw x) (norm_nonneg _) (inv_nonneg.mpr hz.le))
    (by positivity) ((abs_nonneg _).trans hx)

/-- The exact divided difference separates the change of spectral argument
from the change of the affine locations. -/
theorem spectralMeasureStieltjes_map_affine_sub {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {base speed : X → ℝ}
    (hBase : Measurable base) (hSpeed : Measurable speed)
    {D : ℝ} (hD : ∀ᵐ x ∂μ, |speed x| ≤ D) (a b : ℝ)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed a)) z -
      spectralMeasureStieltjes (μ.map (affineSpectralPosition base speed b)) w =
      (z-w)*(∫ x, affineSpectralKernel base speed a z x*
        affineSpectralKernel base speed b w x ∂μ) -
      ((a-b : ℝ):ℂ)*(∫ x, (speed x:ℂ)*(affineSpectralKernel base speed a z x*
        affineSpectralKernel base speed b w x) ∂μ) := by
  rw [spectralMeasureStieltjes_map_affine μ hBase hSpeed a hz,
    spectralMeasureStieltjes_map_affine μ hBase hSpeed b hw,
    ← integral_sub (integrable_affineSpectralKernel μ hBase hSpeed a hz)
      (integrable_affineSpectralKernel μ hBase hSpeed b hw),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_affineSpectralKernel_product μ hBase hSpeed a b hz hw).const_mul _)
      ((integrable_affineSpectralKernel_weighted_product μ hBase hSpeed hD a b hz hw).const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp
    rw [affineSpectralKernel_sub base speed a b hz hw x]
    ring

end LevyProbe
