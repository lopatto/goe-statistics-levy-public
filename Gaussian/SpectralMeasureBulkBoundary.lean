module

public import Gaussian.AffineSubordinationLimit

/-! The real-axis physical branch exists wherever the starting law has
enough mass near every possible subordination argument. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A neighborhood with linear lower mass forces the imaginary part of
every physical solution to remain positive independently of external height. -/
theorem im_subordination_ge_of_linear_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t r c : ℝ} {z m : ℂ} (ht : 0 < t) (hη : 0 ≤ z.im)
    (hr : z.im+Real.sqrt t < r)
    (hMass : ∀ E : ℝ, |E-z.re| ≤ Real.sqrt t →
      ∀ y ∈ Ioo (0 : ℝ) r, c*y ≤ μ.real (Icc (E-y) (E+y)))
    (hm : 0 < m.im) (hM : spectralMeasureStieltjes μ (z+(t : ℂ)*m) = m) :
    c/2 ≤ m.im := by
  let w := z+(t : ℂ)*m
  have hY : w.im = z.im+((t : ℂ)*m).im := Complex.add_im _ _
  have hw : 0 < w.im := by
    rw [hY,Complex.im_ofReal_mul]
    exact add_pos_of_nonneg_of_pos hη (mul_pos ht hm)
  have hShift := norm_subordination_shift_le_sqrt μ ht hη hm hM
  have hEnergy : |w.re-z.re| ≤ Real.sqrt t := by
    rw [show w.re-z.re = ((t : ℂ)*m).re from by unfold w; rw [Complex.add_re]; ring]
    exact (Complex.abs_re_le_norm _).trans hShift
  have hWidth : w.im < r := by
    have hIm := ((le_abs_self ((t : ℂ)*m).im).trans (Complex.abs_im_le_norm _)).trans hShift
    rw [hY]
    linarith only [hIm,hr]
  have h := (div_le_div_of_nonneg_right (hMass _ hEnergy _ ⟨hw,hWidth⟩) (by positivity)).trans
    (measureReal_heightBall_div_le_im_spectralMeasureStieltjes μ hw)
  rw [show c*w.im/(2*w.im)=c/2 by field_simp [hw.ne']] at h
  change spectralMeasureStieltjes μ w = m at hM
  rwa [hM] at h

/-- The physical branch at a real bulk energy is the limit of positive-height
solutions, and it obeys the same lower imaginary-part bound. -/
theorem freeSpectralMeasureStieltjes_bulk_boundary (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t r c E : ℝ} (ht : 0 < t) (hc : 0 < c) (hr : Real.sqrt t < r)
    (hMass : ∀ e : ℝ, |e-E| ≤ Real.sqrt t →
      ∀ y ∈ Ioo (0 : ℝ) r, c*y ≤ μ.real (Icc (e-y) (e+y))) :
    let m₀ := freeSpectralMeasureStieltjes μ t (E : ℂ)
    c/2 ≤ m₀.im ∧ spectralMeasureStieltjes μ ((E : ℂ)+(t : ℂ)*m₀) = m₀ ∧
      Tendsto (fun η : ℝ => freeSpectralMeasureStieltjes μ t ((E : ℂ)+(η : ℂ)*Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 m₀) := by
  intro m₀
  let z := fun η : ℝ => (E : ℂ)+(η : ℂ)*Complex.I
  let m := fun η : ℝ => freeSpectralMeasureStieltjes μ t (z η)
  let l := 𝓝[>] (0 : ℝ)
  let K := Metric.closedBall (0 : ℂ) (Real.sqrt t⁻¹) ∩ {v : ℂ | c/2 ≤ v.im}
  have hηIm (η : ℝ) : (z η).im = η := by
    unfold z
    simp only [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add]
  have hηRe (η : ℝ) : (z η).re = E := by
    unfold z
    simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,Complex.I_re,mul_zero,add_zero]
  have hp : ∀ᶠ η in l, 0 < η ∧ η+Real.sqrt t < r := by
    have hI : Ioo 0 (r-Real.sqrt t) ∈ l := Ioo_mem_nhdsGT (sub_pos.mpr hr)
    exact Filter.mem_of_superset hI fun η hη => ⟨hη.1,by linarith only [hη.2]⟩
  have hSpec : ∀ᶠ η in l, 0 < (m η).im ∧
      spectralMeasureStieltjes μ (z η+(t : ℂ)*m η) = m η := by
    exact hp.mono fun η hη => freeSpectralMeasureStieltjes_spec μ ht.le
      (by simpa only [hηIm] using hη.1)
  have hAbove : ∀ᶠ η in l, 0 ≤ (z η).im ∧ c/2 ≤ (m η).im := by
    filter_upwards [hp,hSpec] with η hη hs
    have hHeight : 0 ≤ (z η).im := by rw [hηIm]; exact hη.1.le
    refine ⟨hHeight, im_subordination_ge_of_linear_mass μ (r := r) ht hHeight
      (by simpa only [hηIm] using hη.2) ?_ hs.1 hs.2⟩
    exact fun e he => hMass e (by simpa only [hηRe] using he)
  have hMem : ∀ᶠ η in l, m η ∈ K := by
    filter_upwards [hSpec,hAbove] with η hs hb
    have hN := sq_norm_subordination_le_inv_time μ ht hb.1 hs.1 hs.2
    refine ⟨?_,hb.2⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (by positivity)]
  have hZ : Tendsto z l (𝓝 (E : ℂ)) := by
    have hz : Continuous z := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hz0 : z 0 = (E : ℂ) := by simp [z]
    rw [← hz0]
    exact (hz.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hFixAff : ∀ᶠ η in l, spectralMeasureStieltjes
      (μ.map (affineSpectralPosition id (fun _ : ℝ => 0) ((fun _ : ℝ => 0) η)))
      (z η+((fun _ : ℝ => t) η : ℂ)*m η) = m η := by
    have he : affineSpectralPosition id (fun _ : ℝ => 0) (0 : ℝ) = id := by
      funext x
      simp [affineSpectralPosition]
    exact hSpec.mono fun η hs => by simpa only [he,Measure.map_id] using hs.2
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hNonbot : NeBot l := inferInstanceAs (NeBot (𝓝[>] (0 : ℝ)))
  obtain ⟨u,hu,hU⟩ := hK.exists_mapClusterPt (Filter.le_principal_iff.mpr (Filter.mem_map.mpr hMem))
  have hIm : 0 < u.im := (half_pos hc).trans_le hu.2
  have hHeight : 0 < ((E : ℂ)+(t : ℂ)*u).im := by
    rw [Complex.add_im,Complex.im_ofReal_mul,Complex.ofReal_im,zero_add]
    exact mul_pos ht hIm
  have hFix := mapClusterPt_affineSubordination_fixed μ measurable_id measurable_const
    tendsto_const_nhds tendsto_const_nhds hZ hU hHeight hFixAff
  have he : affineSpectralPosition id (fun _ : ℝ => 0) 0 = id := by
    funext x
    simp [affineSpectralPosition]
  rw [he,Measure.map_id] at hFix
  have hEq : m₀ = u := freeSpectralMeasureStieltjes_eq_of_positive_solution μ ht
    (by rw [Complex.ofReal_im]) hIm hFix
  rw [hEq]
  refine ⟨hu.2,hFix,?_⟩
  change Tendsto m l (𝓝 u)
  apply tendsto_affineSubordination_of_positive_im μ (base := id) (speed := fun _ : ℝ => 0)
    measurable_id measurable_const ht (half_pos hc) (by rw [Complex.ofReal_im])
    (a := fun _ : ℝ => 0) (a₀ := 0) (t := fun _ : ℝ => t)
    tendsto_const_nhds tendsto_const_nhds hZ hAbove hFixAff hIm
  simpa only [he,Measure.map_id] using hFix

end LevyProbe
