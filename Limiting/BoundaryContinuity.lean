module

public import Limiting.BoundarySector
public import Limiting.NearZero
import Mathlib.Topology.Compactness.Compact

/-! The positive physical Stieltjes boundary value is the limit from the upper half-plane. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace LevyProbe

private def spectralUpper : Set ℂ := {z | 0 < z.im}

private theorem nhdsWithin_spectralUpper_neBot (E : ℝ) :
    (𝓝[spectralUpper] (E : ℂ)).NeBot := by
  let z (η : ℝ) := (E : ℂ) + Complex.I * (η : ℂ)
  have hz0 : z 0 = (E : ℂ) := by simp [z]
  have hz : Continuous z := continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have ht : Tendsto z (𝓝[Ioi (0 : ℝ)] 0) (𝓝[spectralUpper] (E : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [← hz0]
      exact (hz.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      simpa [spectralUpper, z, Complex.I_mul_im] using hη
  exact ht.neBot

private theorem fixedPoint_pair_tendsto {α E : ℝ} {w : ℂ} {F : Filter ℂ}
    (hF : F ≤ 𝓝[spectralUpper] (E : ℂ))
    (hy : Tendsto (fixedPoint α) F (𝓝 w)) (hw : 0 < w.re) :
    Tendsto (fun z => (z, fixedPoint α z)) F
      (𝓝[{v : ℂ × ℂ | 0 ≤ v.1.im ∧ w.re / 2 ≤ v.2.re}] ((E : ℂ), w)) := by
  let b := w.re / 2
  have hb : b < w.re := by dsimp [b]; linarith
  have hz : Tendsto (fun z : ℂ => z) F (𝓝 (E : ℂ)) := hF.trans nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact hz.prodMk_nhds hy
  · have hyRe : ∀ᶠ z in F, b < (fixedPoint α z).re :=
      hy.eventually ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb)
    filter_upwards [hF self_mem_nhdsWithin, hyRe] with z hz hy'
    exact ⟨le_of_lt hz, hy'.le⟩

/-- `SmallE`: the physical upper-half-plane fixed points tend to the positive interior branch
on the real axis. The branch is specified by its nonzero value and its fixed-point equation. -/
theorem fixedPoint_tendsto_real {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) (E : ℝ) :
    ∃ w : ℂ, sectorInterior (α / 2) w ∧ phi α (E : ℂ) w = w ∧
      Tendsto (fixedPoint α) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 w) := by
  let F := 𝓝[spectralUpper] (E : ℂ)
  let : F.NeBot := nhdsWithin_spectralUpper_neBot E
  let y := fixedPoint α
  have hp : 0 < α / 2 := by linarith
  have hp₁ : α / 2 < 1 := by linarith
  let B := |E| + 1
  obtain ⟨c, C, hc, hC, hBounds⟩ := fixedPoint_norm_bounds hα hα₂
    (show 0 ≤ B from by unfold B; positivity)
  let A := ({w : ℂ | sector (α / 2) w} ∩ {w : ℂ | c ≤ ‖w‖}) ∩ Metric.closedBall 0 C
  have hA : IsCompact A := (isCompact_closedBall 0 C).inter_left
    ((isClosed_sector hp hp₁).inter (isClosed_le continuous_const continuous_norm))
  have hNear : {z : ℂ | ‖z‖ < B} ∈ 𝓝 (E : ℂ) := by
    apply (isOpen_lt continuous_norm continuous_const).mem_nhds
    change ‖(E : ℂ)‖ < B
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp [B]
    linarith
  have hmem : ∀ᶠ z in F, y z ∈ A := by
    filter_upwards [nhdsWithin_le_nhds hNear, self_mem_nhdsWithin (s := spectralUpper) (a := (E : ℂ))]
      with z hz hzI
    have h := hBounds z hzI hz.le
    exact ⟨⟨(fixedPoint_spec hα hα₂ hzI).1, h.1⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using h.2⟩
  have hEq (w : ℂ) (hw : w ∈ A) (hcl : MapClusterPt w F y) : phi α (E : ℂ) w = w := by
    let G := comap y (𝓝 w) ⊓ F
    let : G.NeBot := neBot_inf_comap_iff_map'.mpr hcl
    have hGF : G ≤ F := inf_le_right
    have hy : Tendsto y G (𝓝 w) := tendsto_iff_comap.mpr inf_le_left
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (hc.trans_le hw.1.2)
    have hwRe := sector_re_pos_of_ne_zero hp hp₁ hw.1.1 hw₀
    let b := w.re / 2
    let S : Set (ℂ × ℂ) := {v | 0 ≤ v.1.im ∧ b ≤ v.2.re}
    have hb : 0 < b := half_pos hwRe
    have hφ : ContinuousWithinAt (fun v : ℂ × ℂ => phi α v.1 v.2) S ((E : ℂ), w) := by
      simp only [phi_eq_laplaceMoment]
      apply ContinuousWithinAt.div_const
      exact continuousOn_laplaceMoment hp hp₁ (by linarith) le_rfl hb.le (.inr hb) _
        ⟨by simp, by dsimp [b]; linarith⟩
    have hLimit : Tendsto (fun z : ℂ => phi α z (y z)) G (𝓝 (phi α (E : ℂ) w)) :=
      hφ.tendsto.comp (fixedPoint_pair_tendsto hGF hy hwRe)
    have hEvent : (fun z : ℂ => phi α z (y z)) =ᶠ[G] y := by
      filter_upwards [hGF (self_mem_nhdsWithin (s := spectralUpper) (a := (E : ℂ)))] with z hz
      exact (fixedPoint_spec hα hα₂ hz).2
    exact tendsto_nhds_unique (hLimit.congr' hEvent) hy
  obtain ⟨w, hw, hcl⟩ := hA.exists_mapClusterPt_of_frequently hmem.frequently
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (hc.trans_le hw.1.2)
  have hwEq := hEq w hw hcl
  have hInt := sectorInterior_of_real_fixedPoint hα hα₂ hw.1.1 hw₀ hwEq
  refine ⟨w, hInt, hwEq, hA.tendsto_nhds_of_unique_mapClusterPt hmem ?_⟩
  intro v hv hclv
  exact phi_sector_fixedPoint_real_unique hα hα₂ hv.1.1 hw.1.1
    (norm_pos_iff.mp (hc.trans_le hv.1.2)) hw₀ (hEq v hv hclv) hwEq

/-- `bulkpositive`: the density at every nonzero real energy is strictly positive and is the
upper-half-plane limit of the imaginary part of the physical Stieltjes transform. -/
theorem positive_boundary_away_zero {α E : ℝ} (hα : 0 < α) (hα₂ : α < 2) (hE : E ≠ 0) :
    0 < density α E ∧ Tendsto (fun z : ℂ => (stieltjes α z).im / Real.pi)
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (density α E)) := by
  obtain ⟨w, hw, _, hy⟩ := fixedPoint_tendsto_real hα hα₂ E
  let b := w.re / 2
  have hb : 0 < b := half_pos hw.1
  let S : Set (ℂ × ℂ) := {v | 0 ≤ v.1.im ∧ b ≤ v.2.re}
  have hCont : ContinuousWithinAt (fun v : ℂ × ℂ => psi α v.1 v.2)
      S ((E : ℂ), w) := by
    simp only [psi_eq_laplaceMoment]
    exact continuousOn_laplaceMoment (by linarith) (by linarith) (by norm_num) le_rfl hb.le (.inr hb) _
      ⟨by simp, by dsimp [b]; linarith [hw.1]⟩
  have hL := hCont.tendsto.comp (fixedPoint_pair_tendsto le_rfl hy hw.1)
  have hLimit : Tendsto (fun z : ℂ => (stieltjes α z).im / Real.pi)
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 ((psi α (E : ℂ) w).re / Real.pi)) := by
    simpa only [Function.comp_def, stieltjes, Complex.I_mul_im, spectralUpper] using
      (Complex.continuous_re.continuousAt.tendsto.comp hL).div_const Real.pi
  have hd := density_eq_of_upper_limit hLimit
  rw [hd]
  exact ⟨div_pos (re_psi_pos_of_real hα hα₂ hE hw) Real.pi_pos, hLimit⟩

/-- The scalar boundary assertion applies to every real energy. -/
theorem positive_boundary_real {α : ℝ} (hα : 0 < α) (hα₂ : α < 2) (E : ℝ) :
    0 < density α E ∧ Tendsto (fun z : ℂ => (stieltjes α z).im / Real.pi)
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (density α E)) := by
  rcases eq_or_ne E 0 with rfl | hE
  · obtain ⟨c, hc, h⟩ := positive_boundary_near_zero hα hα₂
    exact h 0 ⟨by linarith, hc.le⟩
  · exact positive_boundary_away_zero hα hα₂ hE

end LevyProbe
