module

public import Gaussian.PhysicalRateBoundaryLimit
public import Gaussian.SpectralMeasurePoissonMass

/-! The physical Stieltjes evaluation at a moving bulk center approaches its initial boundary value. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- The physical subordination estimate gives the exact initial limit of the
center rate whenever the initial Stieltjes transform is locally Lipschitz above
the real starting center. Its boundary value is intrinsic to the initial measure. -/
theorem exists_tendsto_physicalCenterRate_of_local_lipschitz
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ}
    {E : ℝ → ℝ} {E₀ : ℝ} {m : ℝ → ℂ}
    (hE : Tendsto E (𝓝[Ioc 0 T] 0) (𝓝 E₀))
    (hPos : ∀ t ∈ Ioc 0 T, 0 < (m t).im)
    (hEq : ∀ t ∈ Ioc 0 T, spectralMeasureStieltjes μ ((E t:ℂ)+(t:ℂ)*m t) = m t)
    {R : ℝ} (hR : 0 < R) {L : ℝ≥0}
    (hLip : LipschitzOnWith L (spectralMeasureStieltjes μ)
      (Metric.ball (E₀:ℂ) R ∩ {z : ℂ | 0 < z.im})) :
    ∃ m₀ : ℂ,
      Tendsto (spectralMeasureStieltjes μ)
        (𝓝[Metric.ball (E₀:ℂ) R ∩ {z : ℂ | 0 < z.im}] (E₀:ℂ)) (𝓝 m₀) ∧
      Tendsto m (𝓝[Ioc 0 T] 0) (𝓝 m₀) ∧
      Tendsto (fun t => (m t).re) (𝓝[Ioc 0 T] 0) (𝓝 m₀.re) := by
  let S : Set ℂ := Metric.ball (E₀:ℂ) R ∩ {z : ℂ | 0 < z.im}
  have hS : (E₀:ℂ) ∈ closure S := by
    apply Metric.mem_closure_iff.2
    intro ε hε
    let η := min ε R/2
    have hη : 0 < η := by dsimp [η]; positivity
    have hηε : η < ε := by dsimp [η]; linarith only [min_le_left ε R,hε]
    have hηR : η < R := by dsimp [η]; linarith only [min_le_right ε R,hR]
    let z : ℂ := (E₀:ℂ)+(η:ℂ)*Complex.I
    have hz : dist z (E₀:ℂ) = η := by
      rw [dist_eq_norm,show z-(E₀:ℂ) = (η:ℂ)*Complex.I by dsimp [z]; ring,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη,Complex.norm_I,mul_one]
    have hzim : 0 < z.im := by simpa [z,Complex.add_im,Complex.mul_im] using hη
    exact ⟨z,⟨Metric.mem_ball.2 (hz ▸ hηR),hzim⟩,by rw [dist_comm,hz]; exact hηε⟩
  let w (t : ℝ) : ℂ := (E t:ℂ)+(t:ℂ)*m t
  have hMember : ∀ᶠ t : ℝ in 𝓝[Ioc 0 T] 0, t ∈ Ioc 0 T := self_mem_nhdsWithin
  have hB : ∀ᶠ t : ℝ in 𝓝[Ioc 0 T] 0, ‖(t:ℂ)*m t‖ ≤ Real.sqrt t :=
    hMember.mono fun t ht => norm_subordination_shift_le_sqrt μ ht.1 (by simp) (hPos t ht) (hEq t ht)
  have hSq : Tendsto Real.sqrt (𝓝[Ioc 0 T] 0) (𝓝 (0:ℝ)) := by
    have h : Tendsto Real.sqrt (𝓝[Ioc (0:ℝ) T] (0:ℝ)) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [Real.sqrt_zero] at h
  have hShift : Tendsto (fun t : ℝ => (t:ℂ)*m t) (𝓝[Ioc 0 T] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hB hSq)
  have hW : Tendsto w (𝓝[Ioc 0 T] 0) (𝓝 (E₀:ℂ)) := by
    have hRe : Tendsto (fun t : ℝ => (E t:ℂ)) (𝓝[Ioc 0 T] 0) (𝓝 (E₀:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hE
    have h := hRe.add hShift
    rwa [add_zero] at h
  have hwS : ∀ᶠ t in 𝓝[Ioc 0 T] 0, w t ∈ S := by
    filter_upwards [hW.eventually (Metric.ball_mem_nhds _ hR),hMember] with t hwt ht
    refine ⟨hwt,?_⟩
    change 0 < (w t).im
    simp only [w,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,add_zero,zero_add]
    exact mul_pos ht.1 (hPos t ht)
  obtain ⟨m₀,h₀,hm⟩ := exists_tendsto_rate_of_boundary_argument hLip hS hW hwS (hMember.mono hEq)
  exact ⟨m₀,h₀,hm,Complex.continuous_re.continuousAt.tendsto.comp hm⟩

end LevyProbe
