module

public import Gaussian.Boundary
public import Gaussian.GOEFlow
public import Gaussian.ResolventScaling
import Mathlib.Topology.Algebra.Order.Field

/-! Positive affine normalization of the finite free-convolution density. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The finite scalar subordination transform scales inversely to the
spectral scale, and its variance time scales quadratically. -/
theorem freeStieltjes_scale {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {a s E η : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hη : 0 < η) :
    freeStieltjes (a • x) (a^2*s) (a*E) (a*η) = (a : ℂ)⁻¹ * freeStieltjes x s E η := by
  let m := freeStieltjes x s E η
  let m' := (a : ℂ)⁻¹*m
  have hOld : SubordinationAt x s E η m := freeStieltjes_isSubordination hn x hs hη
  have hre : m'.re = a⁻¹*m.re := by rw [← Complex.re_ofReal_mul, Complex.ofReal_inv]
  have him : m'.im = a⁻¹*m.im := by rw [← Complex.im_ofReal_mul, Complex.ofReal_inv]
  have hParam (u v : ℝ) : a*u+a^2*s*(a⁻¹*v) = a*(u+s*v) := by
    field_simp [ha.ne']
  have hHeight : 0 < η+s*m.im := add_pos_of_pos_of_nonneg hη (mul_nonneg hs hOld.1.le)
  have hNew : SubordinationAt (a • x) (a^2*s) (a*E) (a*η) m' := by
    refine ⟨by rw [him]; exact mul_pos (inv_pos.mpr ha) hOld.1, ?_⟩
    rw [hre, him, hParam, hParam, traceResolvent_scale x _ _ ha hHeight.ne']
    exact congrArg (fun z : ℂ => (a : ℂ)⁻¹*z) hOld.2
  have hs' : 0 ≤ a^2*s := mul_nonneg (sq_nonneg a) hs
  have hη' : 0 < a*η := mul_pos ha hη
  obtain ⟨w, _, hw⟩ := existsUnique_subordinationAt hn (a • x) (E := a*E) hs' hη'
  exact (hw _ (freeStieltjes_isSubordination hn (a • x) hs' hη')).trans (hw _ hNew).symm

/-- The inverse-spectral-scale factor persists at the real boundary. -/
theorem freeDensity_scale {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (E : ℝ) :
    freeDensity (a • x) (a^2*s) (a*E) = a⁻¹*freeDensity x s E := by
  have hs' : 0 < a^2*s := mul_pos (sq_pos_of_pos ha) hs
  have hOriginal := (finiteEmpirical_subordinationBoundary n x s hn hs).2.2 E
  have hScale := (finiteEmpirical_subordinationBoundary n (a • x) (a^2*s) hn hs').2.2 (a*E)
  have hTimes : Tendsto (a * ·) (𝓝[Ioi (0 : ℝ)] 0) (𝓝[Ioi (0 : ℝ)] 0) :=
    tendsto_iff_comap.mpr (comap_mulLeft_nhdsGT_zero ha).ge
  have hReparam := hScale.comp hTimes
  have hLimit : Tendsto (fun η => (freeStieltjes (a • x) (a^2*s) (a*E) (a*η)).im / Real.pi)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (a⁻¹*freeDensity x s E)) := by
    apply (hOriginal.const_mul a⁻¹).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with η hη
    rw [freeStieltjes_scale hn x ha hs.le hη, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    ring
  let _ : NeBot (𝓝[Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique hReparam hLimit

/-- After translating the origin and positively rescaling the diagonalized
start, the two inverse spectral scale factors still agree exactly. -/
theorem freeDensity_scale_centeredDiagonalEntries {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (b E : ℝ) :
    freeDensity (a • centeredDiagonalEntries b x) (a^2*s) (a*(E-b)) = a⁻¹*freeDensity x s E := by
  rw [freeDensity_scale hn _ ha hs, freeDensity_centeredDiagonalEntries, sub_add_cancel]

/-- `universalityperturbation2`: with the variance time multiplied by the
square of the spatial scale, the chosen bulk label has the reference density at zero. -/
theorem freeDensity_scale_centeredDiagonalEntries_match {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s b ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hb : 0 < freeDensity x s b) :
    let a := freeDensity x s b/ρ
    0 < a ∧ a*ρ = freeDensity x s b ∧
      freeDensity (a • centeredDiagonalEntries b x) (a^2*s) 0 = ρ := by
  let a := freeDensity x s b/ρ
  have ha : 0 < a := div_pos hb hρ
  have hNormalize : a*ρ = freeDensity x s b := div_mul_cancel₀ _ hρ.ne'
  refine ⟨ha, hNormalize, ?_⟩
  calc
    _ = freeDensity (a • centeredDiagonalEntries b x) (a^2*s) (a*(b-b)) := by rw [sub_self, mul_zero]
    _ = a⁻¹*freeDensity x s b := freeDensity_scale_centeredDiagonalEntries hn x ha hs b b
    _ = ρ := by rw [← hNormalize, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

/-- The same affine normalization sends the finite Gaussian law at elapsed
time `s` to the noise around the affine start at elapsed time `a^2*s`. -/
theorem gaussianFrom_map_centered_scale {n : ℕ} (x : UpperEntries n)
    {a : ℝ} (ha : 0 ≤ a) (b s : ℝ) :
    (gaussianFrom x s).map (fun y => a • centeredEntries b y) =
      gaussianFrom (a • centeredEntries b x) (a^2*s) := by
  have hScale : Measurable (fun y : UpperEntries n => a • y) := by fun_prop
  change (gaussianFrom x s).map ((fun y : UpperEntries n => a • y) ∘ centeredEntries b) = _
  rw [← MeasureTheory.Measure.map_map hScale (continuous_centeredEntries b).measurable,
    gaussianFrom_map_centeredEntries, gaussianFrom_map_scale _ ha]

end LevyProbe
