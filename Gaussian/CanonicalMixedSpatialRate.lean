module

public import Gaussian.CanonicalMixedBulkWindow

/-! A stable mixed real transform has the spatial rate modulus at the initial source scale. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The exact real Stieltjes branch has full complex spatial Lipschitz
constant `P / (b*t₀)` throughout the comparison interval. -/
theorem canonicalMixedBulkWindow_norm_transform_sub_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b V P ρ₀ : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hData : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀)
    {t x y : ℝ} (ht : t ∈ Ioc 0 T) (hx : x ∈ Ioo (E-2*R) (E+2*R))
    (hy : y ∈ Ioo (E-2*R) (E+2*R)) :
    ‖freeSpectralMeasureStieltjes μ t (y:ℂ)-freeSpectralMeasureStieltjes μ t (x:ℂ)‖ ≤
      (P/(b*t₀))*|y-x| := by
  let J := Ioo (E-2*R) (E+2*R)
  let I := Icc (min x y) (max x y)
  let m := fun e : ℝ => freeSpectralMeasureStieltjes μ t (e:ℂ)
  have hI : I ⊆ J := (convex_Ioo (E-2*R) (E+2*R)).ordConnected.uIcc_subset hx hy
  have hM : ContinuousOn m J := hData.continuousBranch.comp'
    (continuous_const.prodMk continuous_id).continuousOn (fun e he => ⟨ht,he⟩)
  have hX : x ∈ I := ⟨min_le_left _ _,le_max_left _ _⟩
  have hY : y ∈ I := ⟨min_le_right _ _,le_max_right _ _⟩
  have hPos (e : ℝ) (he : e ∈ I) : 0 < ((e:ℂ)+(t:ℂ)*m e).im := by
    have hM := (div_pos_iff_of_pos_right Real.pi_pos).mp
      (hc.trans_le (hData.physical t ht e (hI he)).1)
    rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
    exact mul_pos ht.1 hM
  have hLip := norm_spectralMeasure_fixed_height_sub_le_of_stability μ hX hY ht.1
    (le_refl (0 : ℝ)) hb (hM.mono hI)
    (fun e he => by simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      (hData.physical t ht e (hI he)).2.2.1.symm)
    (fun e he => by simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hPos e he)
    (fun e he => by simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      (hData.stable t ht e (hI he)))
  exact hLip.trans_eq (by ring)

/-- Two continuous classical center velocities inherit the exact real
spatial rate bound, including their values at variance time zero. -/
theorem canonicalMixedBulkWindow_abs_physical_rate_sub_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b V P ρ₀ : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hb : 0 < b)
    (hData : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀)
    {x y v w : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hExact : ∀ t ∈ Ioc 0 T,
      x t ∈ Ioo (E-2*R) (E+2*R) ∧ y t ∈ Ioo (E-2*R) (E+2*R) ∧
      v t = (freeSpectralMeasureStieltjes μ t (x t:ℂ)).re ∧
      w t = (freeSpectralMeasureStieltjes μ t (y t:ℂ)).re)
    {t : ℝ} (ht : t ∈ Icc 0 T) : |w t-v t| ≤ (P/(b*t₀))*|y t-x t| := by
  have hPos (s : ℝ) (hs : s ∈ Ioc 0 T) : |w s-v s| ≤ (P/(b*t₀))*|y s-x s| := by
    obtain ⟨hx,hy,hv,hw⟩ := hExact s hs
    rw [hv,hw,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (canonicalMixedBulkWindow_norm_transform_sub_le μ hc hb hData hs hx hy)
  rcases lt_or_eq_of_le ht.1 with hp|hZero
  · exact hPos t ⟨hp,ht.2⟩
  · subst t
    let _ : (𝓝[Ioc (0:ℝ) T] 0).NeBot := left_nhdsWithin_Ioc_neBot hT
    have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
    have hL := ((hw 0 h₀).mono Ioc_subset_Icc_self).sub ((hv 0 h₀).mono Ioc_subset_Icc_self)
    have hR := ((hy 0 h₀).mono Ioc_subset_Icc_self).sub ((hx 0 h₀).mono Ioc_subset_Icc_self)
    have hMem : ∀ᶠ s : ℝ in 𝓝[Ioc (0:ℝ) T] 0, s ∈ Ioc 0 T := self_mem_nhdsWithin
    exact le_of_tendsto_of_tendsto hL.abs (hR.abs.const_mul _) (hMem.mono hPos)

end LevyProbe
