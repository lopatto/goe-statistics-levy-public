module

public import Gaussian.ActualInterpolationPoissonUpper
public import Gaussian.SpectralMeasureLocalPoissonLimit

/-! The actual mixed density at initial time agrees with the positive-time boundary limit. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The positive-time density of the actual continuous-plus-atomic
reference tends to its inverse-label density at every interior energy
separated from the exterior particles. The energy may move in the limit. -/
theorem tendsto_interpolationReference_initial_density
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ transport : ℝ → ℝ} (hQ : Measurable transport)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hSame : EqOn transport ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hD : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), HasDerivAt ψ (deriv ψ x) x)
    (hDC : ContinuousOn (deriv ψ) (Ioo (lo : ℝ) (hi : ℝ)))
    {L : ℝ} (hL : 0 < L) (hPos : ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), L ≤ deriv ψ x)
    {E r : ℝ} (hr : 0 < r) (hWindow : Icc (E-r) (E+r) ⊆ Ioo (ψ lo) (ψ hi))
    (hOuter : ∀ i : Fin n, i ∉ Icc lo hi → transport i ∉ Icc (E-r) (E+r))
    {Y : Type*} {l : Filter Y} [l.IsCountablyGenerated] {s e : Y → ℝ} {m : Y → ℂ}
    (hT : Tendsto s l (𝓝 0)) (hE : Tendsto e l (𝓝 E)) :
    let μ := (interpolationBaseLabelMeasure p lo hi).map transport
    let hℝ : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h.le
    let q := classicalSpectralLocation (clampedCentralLabel (lo : ℝ) (hi : ℝ) hℝ ψ)
    let ρ := inverseTransportDensity (n : ℝ)⁻¹ (deriv ψ) q
    (∀ᶠ y in l, 0 < s y ∧ 0 < (m y).im ∧
      spectralMeasureStieltjes μ ((e y : ℂ)+(s y : ℂ)*m y) = m y) →
    Tendsto (fun y => (m y).im/Real.pi) l (𝓝 (ρ E)) := by
  intro μ hℝ q ρ hFix
  let _ : IsProbabilityMeasure (interpolationBaseLabelMeasure p lo hi) :=
    isProbabilityMeasure_interpolationBaseLabelMeasure hp₀ hp₁ h
  let _ : IsProbabilityMeasure μ :=
    ⟨by dsimp only [μ]; rw [Measure.map_apply hQ MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let J := Icc (E-r) (E+r)
  let clip := fun x : ℝ => max (E-r) (min (E+r) x)
  let f := ρ ∘ clip
  have hEJ : E ∈ J := ⟨sub_le_self _ hr.le,le_add_of_nonneg_right hr.le⟩
  have hEnds : E-r ≤ E+r := hEJ.1.trans hEJ.2
  have hClip (x : ℝ) : clip x ∈ J := ⟨le_max_left _ _,max_le hEnds (min_le_left _ _)⟩
  have hfρ (x : ℝ) (hx : x ∈ J) : f x = ρ x := by
    have he : clip x = x := by unfold clip; rw [min_eq_right hx.2,max_eq_right hx.1]
    exact congrArg ρ he
  have hPositive (x : ℝ) (hx : x ∈ Ioo (lo : ℝ) (hi : ℝ)) : 0 < deriv ψ x :=
    hL.trans_le (hPos x hx)
  have hρC : ContinuousOn ρ J := by
    intro x hx
    have hIn := (inverseCentralLabel_mem_and_eq hℝ hC hS (hWindow hx)).1
    have hq := (hasDerivAt_inverseCentralLabel hℝ hC hS (hWindow hx) hD hPositive).continuousAt
    have hd := (hDC (q x) hIn).continuousAt (isOpen_Ioo.mem_nhds hIn)
    have hComp : ContinuousAt (fun y => deriv ψ (q y)) x := hd.comp hq
    exact (continuousAt_const.div hComp (hPositive (q x) hIn).ne').continuousWithinAt
  have hfC : Continuous f :=
    hρC.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hClip
  have hBound (x : ℝ) (hx : x ∈ J) : ‖f x‖ ≤ (n : ℝ)⁻¹/L := by
    have hIn := (inverseCentralLabel_mem_and_eq hℝ hC hS (hWindow hx)).1
    rw [hfρ x hx]
    change ‖(n : ℝ)⁻¹/deriv ψ (q x)‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (hPositive _ hIn).le)]
    exact div_le_div_of_nonneg_left (by positivity) hL (hPos _ hIn)
  have hLocal (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ x in J, g x ∂μ) = ∫ x in J, f x*g x := by
    have hExact := integral_interpolationBaseLabelMeasure_map_eq_inverseDensity hp₀ hp₁ h.le hQ hC hS
      hSame hD hPositive measurableSet_Icc hWindow hOuter hg
    refine hExact.trans (setIntegral_congr_fun measurableSet_Icc ?_)
    intro x hx
    change ρ x*g x = f x*g x
    rw [hfρ x hx]
  have hLim := tendsto_freeSpectralMeasure_density_time_zero_of_local_density μ hr
    (div_nonneg (by positivity) hL.le) hfC.measurable hfC.continuousOn hBound hLocal hT hE hFix
  simpa only [hfρ E hEJ] using hLim

/-- At a matched initial center the inverse-label density is the common
endpoint density, with the exact finite label normalization. -/
theorem inverseTransportDensity_initial_center_eq
    {n : ℕ} (hn : 0 < n) {lo hi a E ρ₀ : ℝ} (h : lo ≤ hi)
    {ψ : ℝ → ℝ} (hC : ContinuousOn ψ (Icc lo hi)) (hS : StrictMonoOn ψ (Icc lo hi))
    (ha : a ∈ Ioo lo hi) (hE : ψ a = E)
    (hd : deriv ψ a = ((n : ℝ)*ρ₀)⁻¹) :
    inverseTransportDensity (n : ℝ)⁻¹ (deriv ψ)
      (classicalSpectralLocation (clampedCentralLabel lo hi h ψ)) E = ρ₀ := by
  have hIn : E ∈ Ioo (ψ lo) (ψ hi) := by
    rw [← hE]
    exact ⟨hS (left_mem_Icc.mpr h) (Ioo_subset_Icc_self ha) ha.1,
      hS (Ioo_subset_Icc_self ha) (right_mem_Icc.mpr h) ha.2⟩
  have hQ := inverseCentralLabel_mem_and_eq h hC hS hIn
  have he : classicalSpectralLocation (clampedCentralLabel lo hi h ψ) E = a :=
    hS.injOn (Ioo_subset_Icc_self hQ.1) (Ioo_subset_Icc_self ha) (hQ.2.trans hE.symm)
  rw [inverseTransportDensity,he,hd,div_inv_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_mul]

end LevyProbe
