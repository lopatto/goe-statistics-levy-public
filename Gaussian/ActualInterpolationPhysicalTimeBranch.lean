module

public import Gaussian.InterpolationPhysicalBranch

/-! The exact mixed physical branch has joint positive-time bulk continuity and stability. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The uniform positive internal mass selects a continuous real physical
solution as its time and external energy vary. -/
theorem continuousOn_spectralMeasure_real_branch_of_im_floor
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {S J : Set ℝ} {m : ℝ → ℝ → ℂ}
    (hTimes : ∀ t ∈ S, 0 < t) {c : ℝ} (hc : 0 < c)
    (hBranch : ∀ t ∈ S, ∀ E ∈ J, c ≤ (m t E).im ∧
      spectralMeasureStieltjes μ ((E : ℂ)+(t : ℂ)*m t E) = m t E) :
    ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (S ×ˢ J) := by
  intro p hp
  let l := 𝓝[S ×ˢ J] p
  have hId : affineSpectralPosition id (fun _ : ℝ => (0 : ℝ)) 0 = id := by
    funext x
    simp [affineSpectralPosition]
  have hT : Tendsto (fun q : ℝ × ℝ => q.1) l (𝓝 p.1) :=
    continuous_fst.continuousWithinAt
  have hE : Tendsto (fun q : ℝ × ℝ => (q.2 : ℂ)) l (𝓝 (p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousWithinAt
  have hAbove : ∀ᶠ q : ℝ × ℝ in l, 0 ≤ (q.2 : ℂ).im ∧ c ≤ (m q.1 q.2).im :=
    Filter.mem_of_superset self_mem_nhdsWithin fun q hq =>
      ⟨by rw [Complex.ofReal_im],(hBranch q.1 hq.1 q.2 hq.2).1⟩
  have hF : ∀ᶠ q : ℝ × ℝ in l,
      spectralMeasureStieltjes (μ.map (affineSpectralPosition id (fun _ : ℝ => 0) 0))
        ((q.2 : ℂ)+(q.1 : ℂ)*m q.1 q.2) = m q.1 q.2 :=
    Filter.mem_of_superset self_mem_nhdsWithin fun q hq => by
      change spectralMeasureStieltjes (μ.map (affineSpectralPosition id (fun _ : ℝ => 0) 0))
        ((q.2 : ℂ)+(q.1 : ℂ)*m q.1 q.2) = m q.1 q.2
      simpa only [hId,Measure.map_id] using (hBranch q.1 hq.1 q.2 hq.2).2
  exact tendsto_affineSubordination_of_positive_im μ measurable_id measurable_const
    (hTimes p.1 hp.1) hc (by rw [Complex.ofReal_im]) (a := fun _ : ℝ×ℝ => 0)
    (a₀ := 0) tendsto_const_nhds hT hE hAbove hF
    (hc.trans_le (hBranch p.1 hp.1 p.2 hp.2).1)
    (by simpa only [hId,Measure.map_id] using (hBranch p.1 hp.1 p.2 hp.2).2)

/-- The exact mixed reference yields the real physical branch, lower and
upper density bounds, and a stable squared-pole estimate throughout a
positive-time region contained in its initial smooth bulk. -/
theorem interpolationReference_physical_real_time_branch
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {lo hi : Fin n} (h : lo < hi)
    {ψ : ℝ → ℝ} (hQ : Measurable ψ)
    (hC : ContinuousOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (hS : StrictMonoOn ψ (Icc (lo : ℝ) (hi : ℝ)))
    (particles : Fin n → ℝ) {S J : Set ℝ} {L V P r : ℝ} (hL : 0 < L)
    (hLip : ∀ x ∈ Icc (lo : ℝ) (hi : ℝ), ∀ y ∈ Icc (lo : ℝ) (hi : ℝ),
      |ψ x-ψ y| ≤ L*|x-y|)
    (hTimes : ∀ t ∈ S, 0 < t ∧ Real.sqrt t < r ∧ t*P ≤ 1/4)
    (hGeom : ∀ t ∈ S, ∀ E ∈ J,
      ψ lo+Real.sqrt t+r ≤ E ∧ E+Real.sqrt t+r ≤ ψ hi) :
    let μ := interpolationReferenceMeasure p lo hi ψ particles
    let m := fun t E => freeSpectralMeasureStieltjes μ t (E : ℂ)
    (∀ t ∈ S, ∀ E ∈ J, ∀ w : ℂ, 0 < w.im → |w.re-E| ≤ Real.sqrt t →
      (spectralMeasureStieltjes μ w).im ≤ V ∧ ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ P) →
    ContinuousOn (fun q : ℝ × ℝ => m q.1 q.2) (S ×ˢ J) ∧
    (∀ t ∈ S, ∀ E ∈ J,
      ((n : ℝ)*L)⁻¹ ≤ (m t E).im ∧ (m t E).im ≤ V ∧
      spectralMeasureStieltjes μ ((E : ℂ)+(t : ℂ)*m t E) = m t E ∧
      Tendsto (fun η : ℝ => freeSpectralMeasureStieltjes μ t ((E : ℂ)+(η : ℂ)*Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (m t E))) ∧
    ∀ t ∈ S, ∀ E ∈ J,
      let w := (E : ℂ)+(t : ℂ)*m t E
      let K := ∫ x, (spectralCauchyKernel w x)^2 ∂μ
      ‖K‖ ≤ P ∧ (3/4 : ℝ) ≤ (1-(t : ℂ)*K).re := by
  intro μ m hPole
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_interpolationReferenceMeasure hp₀ hp₁ h hQ particles
  have hc : 0 < ((n : ℝ)*L)⁻¹ :=
    inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt lo.isLt)) hL)
  have hBase (t : ℝ) (ht : t ∈ S) (E : ℝ) (he : E ∈ J) :=
    freeSpectralMeasureStieltjes_interpolationReference_boundary hp₀ hp₁ h hQ hC hS particles hL hLip
      (hTimes t ht).1 (hTimes t ht).2.1 (hGeom t ht E he).1 (hGeom t ht E he).2
  refine ⟨continuousOn_spectralMeasure_real_branch_of_im_floor μ (fun t ht => (hTimes t ht).1) hc
    (fun t ht e he => ⟨(hBase t ht e he).1,(hBase t ht e he).2.1⟩),?_⟩
  have hAt (t : ℝ) (ht : t ∈ S) (E : ℝ) (he : E ∈ J) :
      let w := (E : ℂ)+(t : ℂ)*m t E
      (m t E).im ≤ V ∧ ‖∫ x, (spectralCauchyKernel w x)^2 ∂μ‖ ≤ P := by
    intro w
    have hTime := (hTimes t ht).1
    have hB := hBase t ht E he
    have hPos : 0 < (m t E).im := hc.trans_le hB.1
    have hw : 0 < w.im := by
      dsimp only [w]
      rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
      exact mul_pos hTime hPos
    have hShift : ‖(t : ℂ)*m t E‖ ≤ Real.sqrt t :=
      norm_subordination_shift_le_sqrt μ hTime (by rw [Complex.ofReal_im]) hPos hB.2.1
    have hEnergy : |w.re-E| ≤ Real.sqrt t := by
      dsimp only [w]
      rw [Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
      exact (Complex.abs_re_le_norm _).trans hShift
    have hFixed : spectralMeasureStieltjes μ w = m t E := hB.2.1
    have hR := hPole t ht E he w hw hEnergy
    rwa [hFixed] at hR
  refine ⟨fun t ht E he => ⟨(hBase t ht E he).1,(hAt t ht E he).1,(hBase t ht E he).2⟩,?_⟩
  intro t ht E he w K
  have hK : ‖K‖ ≤ P := (hAt t ht E he).2
  have hNorm : ‖(t : ℂ)*K‖ ≤ 1/4 := by
    rw [norm_mul,Complex.norm_of_nonneg (hTimes t ht).1.le]
    exact (mul_le_mul_of_nonneg_left hK (hTimes t ht).1.le).trans (hTimes t ht).2.2
  refine ⟨hK,?_⟩
  rw [Complex.sub_re,Complex.one_re]
  have hReal := ((le_abs_self _).trans (Complex.abs_re_le_norm ((t : ℂ)*K))).trans hNorm
  linarith only [hReal]

end LevyProbe
