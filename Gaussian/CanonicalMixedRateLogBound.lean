module

public import Gaussian.CanonicalMixedBulkWindow
public import Gaussian.SpectralPhysicalRateLogBound

/-! The original source scale gives the logarithmic velocity over the full mixed window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A single all-height estimate for the initial law bounds the physical
real transform throughout the comparison interval. The continuous
classical velocity satisfies the same estimate at time zero. -/
theorem canonicalMixedBulkWindow_log_transform_and_velocity
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b P ρ₀ V N a : ℝ}
    (hT : 0 < T) (hR : 0 < R) (hc : 0 < c) (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hN : 2 ≤ N) (ha : 0 ≤ a) (hBase : N^(-a) ≤ t₀)
    (hData : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀) :
    let S := Ioc (0 : ℝ) T
    let I := Icc (0 : ℝ) T
    let J := Ioo (E-2*R) (E+2*R)
    let A := ((P+1+7*V+5*a*V)/Real.log 2)*Real.log N
    let m := fun t e => freeSpectralMeasureStieltjes μ t (e:ℂ)
    let γ := fun t => classicalSpectralLocation (fun e => (freeSpectralMeasureLaw μ t).real (Iic e))
      (μ.real (Iic E))
    (∀ t ∈ S, ∀ e ∈ J, ‖m t e‖ ≤ A) ∧
    ∃ rate : ℝ → ℝ, ContinuousOn rate I ∧
      (∀ t ∈ S, rate t = (m t (γ t)).re) ∧
      Tendsto (fun t => (m t (γ t)).re) (𝓝[S] 0) (𝓝 (rate 0)) ∧
      (∀ t ∈ I, HasDerivWithinAt γ (-(rate t)) I t ∧ |rate t| ≤ A) ∧
      ∀ t ∈ I, ∀ s ∈ I, |γ t-γ s| ≤ A*|t-s| := by
  intro S I J A m γ
  obtain ⟨rate,hrC,hrExact,hrLim,hγC,hDer⟩ := hData.velocity
  have ht₀ : 0 < t₀ := (Real.rpow_pos_of_pos (by linarith only [hN]) _).trans_le hBase
  have hNorm (t : ℝ) (ht : t ∈ S) (e : ℝ) (he : e ∈ J) : ‖m t e‖ ≤ A := by
    have hInside : |e-E|+Real.sqrt t ≤ 2*R+Real.sqrt T :=
      add_le_add (abs_le.mpr ⟨by linarith only [he.1],by linarith only [he.2]⟩)
        (Real.sqrt_le_sqrt ht.2)
    have hM := hData.physical t ht e he
    have hIm : 0 < (m t e).im :=
      (div_pos_iff_of_pos_right Real.pi_pos).mp (hc.trans_le hM.1)
    apply norm_spectralMeasure_real_root_le_log_of_initial_poles μ ht.1 hIm hM.2.2.1 hInside
      hN ha hV hP hBase
    · intro q hq η hη
      exact (hData.initialPole ⟨q,η⟩ (ht₀.trans_le hη) hq).1
    · intro q hq η hη
      exact (hData.initialPole ⟨q,η⟩ hη.1 hq).2
  have hCenter (t : ℝ) (ht : t ∈ S) : γ t ∈ J := by
    have h := (hData.classical.2 t (Ioc_subset_Icc_self ht)).1
    exact ⟨by linarith only [h.1,hR],by linarith only [h.2,hR]⟩
  have hRatePos (t : ℝ) (ht : t ∈ S) : |rate t| ≤ A := by
    rw [hrExact t ht]
    exact (Complex.abs_re_le_norm _).trans (hNorm t ht _ (hCenter t ht))
  have hRateZero : |rate 0| ≤ A := by
    let _ : (𝓝[S] 0).NeBot := left_nhdsWithin_Ioc_neBot hT
    apply le_of_tendsto hrLim.abs
    filter_upwards [self_mem_nhdsWithin (s := S) (a := (0 : ℝ))] with t ht
    exact (Complex.abs_re_le_norm _).trans (hNorm t ht _ (hCenter t ht))
  have hRate (t : ℝ) (ht : t ∈ I) : |rate t| ≤ A := by
    rcases lt_or_eq_of_le ht.1 with hPos|hZero
    · exact hRatePos t ⟨hPos,ht.2⟩
    · subst t
      exact hRateZero
  refine ⟨hNorm,rate,hrC,hrExact,hrLim,fun t ht => ⟨hDer t ht,hRate t ht⟩,?_⟩
  intro t ht s hs
  have hD (u : ℝ) (hu : u ∈ I) : ‖-(rate u)‖ ≤ A := by
    simpa only [norm_neg,Real.norm_eq_abs] using hRate u hu
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hDer hD hs ht

end LevyProbe
