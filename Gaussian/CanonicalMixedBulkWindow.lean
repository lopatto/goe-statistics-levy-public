module

public import Gaussian.CanonicalMixedCenterRate
public import Gaussian.LSYMixedMaterialDensityBulk

/-! Exact true-law mixed bulk data for classical transport and cutoff comparison. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The real physical branch and the fixed classical rank in the same
closed-time bulk window of the mixed probability law. -/
structure CanonicalMixedBulkWindow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (E R T t₀ c D b V P ρ₀ : ℝ) : Prop where
  initialContinuous : ContinuousOn (fun e : ℝ => μ.real (Iic e)) (Icc (E-R) (E+R))
  initialCumulativeBounds : ∀ x ∈ Icc (E-R) (E+R), ∀ y ∈ Icc (E-R) (E+R), x ≤ y →
    c*(y-x) ≤ μ.real (Iic y)-μ.real (Iic x) ∧ μ.real (Iic y)-μ.real (Iic x) ≤ D*(y-x)
  initialPole : ∀ z : ℂ, 0 < z.im → |z.re-E| ≤ 2*R+Real.sqrt T →
    (spectralMeasureStieltjes μ z).im ≤ V ∧ ‖∫ x, (spectralCauchyKernel z x)^2 ∂μ‖ ≤ P/t₀
  continuousBranch : ContinuousOn (fun q : ℝ×ℝ =>
    freeSpectralMeasureStieltjes μ q.1 (q.2:ℂ)) (Ioc 0 T ×ˢ Ioo (E-2*R) (E+2*R))
  physical : ∀ t ∈ Ioc 0 T, ∀ e ∈ Ioo (E-2*R) (E+2*R),
    let m := freeSpectralMeasureStieltjes μ t (e:ℂ)
    c ≤ m.im/Real.pi ∧ m.im/Real.pi ≤ D ∧
    spectralMeasureStieltjes μ ((e:ℂ)+(t:ℂ)*m) = m ∧
    (freeSpectralMeasureLaw μ t).real (Iic e) = spectralMeasureFreeCDFAt μ t (e:ℂ) m
  boundary : ∀ t ∈ Ioc 0 T, ∀ e ∈ Ioo (E-2*R) (E+2*R),
    Tendsto (fun η : ℝ => freeSpectralMeasureStieltjes μ t ((e:ℂ)+(η:ℂ)*Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (freeSpectralMeasureStieltjes μ t (e:ℂ)))
  stable : ∀ t ∈ Ioc 0 T, ∀ e ∈ Ioo (E-2*R) (E+2*R),
    let m := freeSpectralMeasureStieltjes μ t (e:ℂ)
    let w := (e:ℂ)+(t:ℂ)*m
    let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
    ‖K‖ ≤ P/t₀ ∧ b ≤ (1-(t:ℂ)*K).re
  classical :
    let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
    let γ := fun t => classicalSpectralLocation (F t) (μ.real (Iic E))
    γ 0 = E ∧
    ∀ t ∈ Icc 0 T, γ t ∈ Ioo (E-R) (E+R) ∧ F t (γ t) = μ.real (Iic E) ∧
      |γ t-E| ≤ 2*D*Real.sqrt t/c
  velocity :
    let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
    let γ := fun t => classicalSpectralLocation (F t) (μ.real (Iic E))
    let m := fun t e => freeSpectralMeasureStieltjes μ t (e:ℂ)
    ∃ rate : ℝ → ℝ, ContinuousOn rate (Icc 0 T) ∧
      (∀ t ∈ Ioc 0 T, rate t = (m t (γ t)).re) ∧
      Tendsto (fun t => (m t (γ t)).re) (𝓝[Ioc 0 T] 0) (𝓝 (rate 0)) ∧
      ContinuousOn γ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (-(rate t)) (Icc 0 T) t
  densityError : ∀ t ∈ Ioc 0 T, ∀ e ∈ Ioo (E-2*R) (E+2*R),
    let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
    let γ := classicalSpectralLocation (F t) (μ.real (Iic E))
    let ρ := fun x : ℝ => (freeSpectralMeasureStieltjes μ t (x:ℂ)).im/Real.pi
    |ρ e-ρ γ| ≤ ((P/(b*Real.pi))/t₀)*|e-γ| ∧
    |ρ γ-ρ₀| ≤ ((D*P/b)/t₀)*t

/-- The actual real branch, its all-height initial pole estimate and the
matched inverse-transport density give all mixed bulk data on one interval. -/
theorem canonicalMixedBulkWindow_of_physical_bounds
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b V P ρ₀ : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (ht₀ : 0 < t₀) (hc : 0 < c) (hD : 0 ≤ D)
    (hb : 0 < b) (hP : 0 ≤ P) (hScale : 2*D*Real.sqrt T < c*R) (hAtom : μ {E} = 0)
    (hInitialC : ContinuousOn (fun x : ℝ => μ.real (Iic x)) (Icc (E-R) (E+R)))
    (hInitialBounds : ∀ x ∈ Icc (E-R) (E+R), ∀ y ∈ Icc (E-R) (E+R), x ≤ y →
      c*(y-x) ≤ μ.real (Iic y)-μ.real (Iic x) ∧ μ.real (Iic y)-μ.real (Iic x) ≤ D*(y-x)) :
    let S := Ioc (0 : ℝ) T
    let J := Ioo (E-2*R) (E+2*R)
    let m := fun t e => freeSpectralMeasureStieltjes μ t (e:ℂ)
    ContinuousOn (fun q : ℝ×ℝ => m q.1 q.2) (S ×ˢ J) →
    (∀ t ∈ S, ∀ e ∈ J, c ≤ (m t e).im/Real.pi ∧ (m t e).im/Real.pi ≤ D ∧
      spectralMeasureStieltjes μ ((e:ℂ)+(t:ℂ)*m t e) = m t e ∧
      Tendsto (fun η : ℝ => freeSpectralMeasureStieltjes μ t ((e:ℂ)+(η:ℂ)*Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (m t e))) →
    (∀ t ∈ S, ∀ e ∈ J,
      let w := (e:ℂ)+(t:ℂ)*m t e
      let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
      ‖K‖ ≤ P/t₀ ∧ b ≤ (1-(t:ℂ)*K).re) →
    (∀ z : ℂ, 0 < z.im → |z.re-E| ≤ 2*R+Real.sqrt T →
      (spectralMeasureStieltjes μ z).im ≤ V ∧ ‖∫ x, (spectralCauchyKernel z x)^2 ∂μ‖ ≤ P/t₀) →
    (∀ γ : ℝ → ℝ, Tendsto γ (𝓝[S] 0) (𝓝 E) →
      Tendsto (fun t => (m t (γ t)).im/Real.pi) (𝓝[S] 0) (𝓝 ρ₀)) →
    CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀ := by
  intro S J m hJoint hPhysical hStable hPole hDensityLimit
  let F := fun t e => (freeSpectralMeasureLaw μ t).real (Iic e)
  have hInitialPole (z : ℂ) (hz : z ∈ Metric.ball (E:ℂ) R ∩ {w : ℂ | 0 < w.im}) :
      ‖∫ x, (spectralCauchyKernel z x)^2 ∂μ‖ ≤ P/t₀ := by
    have hz' : ‖z-(E:ℂ)‖ < R := by simpa only [Metric.mem_ball,dist_eq_norm] using hz.1
    have hRe := Complex.abs_re_le_norm (z-(E:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at hRe
    exact (hPole z hz.2 (hRe.trans (hz'.le.trans (by linarith only [hR,Real.sqrt_nonneg T])))).2
  obtain ⟨hZero,hRank,hVelocity⟩ := exists_freeSpectralMeasureLaw_classical_center_rate μ
    hT hR hc hD (div_nonneg hP ht₀.le) hScale hAtom hInitialC (fun x hx y hy hxy => (hInitialBounds x hx y hy hxy).1)
    hJoint hPhysical hInitialPole
  let γ := fun t => classicalSpectralLocation (F t) (μ.real (Iic E))
  have hPos (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) : 0 < (m t e).im :=
    (div_pos_iff_of_pos_right Real.pi_pos).mp (hc.trans_le (hPhysical t ht e he).1)
  have hTrue (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) :
      F t e = spectralMeasureFreeCDFAt μ t (e:ℂ) (m t e) := by
    have hW : 0 < ((e:ℂ)+(t:ℂ)*m t e).im := by
      rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
      exact mul_pos ht.1 (hPos t ht e he)
    exact freeSpectralMeasureLaw_CDF_eq_physical μ ht.1 hW (hPhysical t ht e he).2.2.2
  have hMem (t : ℝ) (ht : t ∈ S) : γ t ∈ J := by
    have h := (hRank t (Ioc_subset_Icc_self ht)).1
    exact ⟨by linarith only [h.1,hR],by linarith only [h.2,hR]⟩
  have hFull (t : ℝ) (ht : t ∈ S) :
      spectralMeasureFreeCDFAt μ t (γ t:ℂ) (m t (γ t)) = μ.real (Iic E) :=
    (hTrue t ht _ (hMem t ht)).symm.trans (hRank t (Ioc_subset_Icc_self ht)).2.1
  refine ⟨hInitialC,hInitialBounds,hPole,hJoint,?_,fun t ht e he => (hPhysical t ht e he).2.2.2,
    hStable,⟨hZero,hRank⟩,hVelocity,?_⟩
  · intro t ht e he
    obtain ⟨hLower,hUpper,hFix,_⟩ := hPhysical t ht e he
    exact ⟨hLower,hUpper,hFix,hTrue t ht e he⟩
  · intro t ht e he
    obtain ⟨rate,_,_,_,hγ,_⟩ := hVelocity
    have hStart : Tendsto γ (𝓝[S] 0) (𝓝 E) := by
      rw [← hZero]
      exact (hγ 0 (left_mem_Icc.mpr hT)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset self_mem_nhdsWithin Ioc_subset_Icc_self)
    exact mixed_density_at_physical_energy_sub_initial_center_le μ hT ht₀ hP hb
      hγ hMem hJoint
      (fun s hs x hx => ⟨hPos s hs x hx,(hPhysical s hs x hx).2.1,(hPhysical s hs x hx).2.2.1.symm⟩)
      (fun s hs u hu => (hFull s hs).trans (hFull u hu).symm)
      (hDensityLimit γ hStart) hStable ht he

end LevyProbe
