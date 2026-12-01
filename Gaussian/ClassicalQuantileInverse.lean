module

public import Gaussian.ClassicalQuantileRigidity
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! The classical quantile is the local inverse of a strictly increasing cumulative. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- At an interior energy where the cumulative is strictly increasing,
the classical threshold quantile returns that energy. -/
theorem classicalSpectralLocation_cdf_of_strictMonoOn {F : ℝ → ℝ}
    (hMono : Monotone F) {lo hi x : ℝ} (hStrict : StrictMonoOn F (Ioo lo hi))
    (hx : x ∈ Ioo lo hi) :
    classicalSpectralLocation F (F x) = x := by
  unfold classicalSpectralLocation
  rw [show {E : ℝ | F x ≤ F E} = Ici x from ?_,csInf_Ici]
  ext y
  constructor
  · intro hy
    by_contra hxy
    have hyx := lt_of_not_ge hxy
    obtain ⟨z,hz₁,hz₂⟩ := exists_between ((max_lt_iff).2 ⟨hyx,hx.1⟩)
    have hz : z ∈ Ioo lo hi := ⟨(le_max_right _ _).trans_lt hz₁,hz₂.trans hx.2⟩
    exact (not_lt_of_ge hy) ((hMono ((le_max_left _ _).trans hz₁.le)).trans_lt
      (hStrict hz hx hz₂))
  · exact fun hy => hMono hy

private theorem classicalSpectralLocation_between {F : ℝ → ℝ} (hF : Continuous F)
    (hMono : Monotone F) {lo hi u v q : ℝ} (hStrict : StrictMonoOn F (Ioo lo hi))
    (hu : u ∈ Ioo lo hi) (hv : v ∈ Ioo lo hi) (huv : u ≤ v)
    (hq : q ∈ Ioo (F u) (F v)) :
    classicalSpectralLocation F q ∈ Ioo u v ∧ F (classicalSpectralLocation F q) = q := by
  obtain ⟨x,hx,hxq⟩ := intermediate_value_Icc huv hF.continuousOn ⟨hq.1.le,hq.2.le⟩
  have hxI : x ∈ Ioo lo hi := ⟨hu.1.trans_le hx.1,hx.2.trans_lt hv.2⟩
  rw [← hxq,classicalSpectralLocation_cdf_of_strictMonoOn hMono hStrict hxI]
  have hu' : u < x := (hStrict.lt_iff_lt hu hxI).1 (hxq ▸ hq.1)
  have hv' : x < v := (hStrict.lt_iff_lt hxI hv).1 (hxq ▸ hq.2)
  exact ⟨⟨hu',hv'⟩,rfl⟩

theorem continuousAt_classicalSpectralLocation_cdf_of_strictMonoOn {F : ℝ → ℝ}
    (hF : Continuous F) (hMono : Monotone F) {lo hi x : ℝ}
    (hStrict : StrictMonoOn F (Ioo lo hi)) (hx : x ∈ Ioo lo hi) :
    ContinuousAt (classicalSpectralLocation F) (F x) := by
  have hQ := classicalSpectralLocation_cdf_of_strictMonoOn hMono hStrict hx
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let δ := min (ε/2) (min ((x-lo)/2) ((hi-x)/2))
  have hδ : 0 < δ := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.mpr hx.1)) (half_pos (sub_pos.mpr hx.2)))
  have hδε : δ ≤ ε/2 := min_le_left _ _
  have hδL : δ ≤ (x-lo)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδH : δ ≤ (hi-x)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hu : x-δ ∈ Ioo lo hi := ⟨by linarith only [hδL,hx.1],
    by linarith only [hδ,hx.2]⟩
  have hv : x+δ ∈ Ioo lo hi := ⟨by linarith only [hδ,hx.1],
    by linarith only [hδH,hx.2]⟩
  have huF : F (x-δ) < F x := hStrict hu hx (by linarith only [hδ])
  have hvF : F x < F (x+δ) := hStrict hx hv (by linarith only [hδ])
  have hN : Ioo (F (x-δ)) (F (x+δ)) ∈ 𝓝 (F x) := Ioo_mem_nhds huF hvF
  apply Filter.mem_of_superset hN
  intro q hq
  have hB := (classicalSpectralLocation_between hF hMono hStrict hu hv
    (by linarith only [hδ]) hq).1
  change dist (classicalSpectralLocation F q) (classicalSpectralLocation F (F x)) < ε
  rw [Real.dist_eq,hQ,abs_lt]
  exact ⟨by linarith only [hB.1,hδε,hε],by linarith only [hB.2,hδε,hε]⟩

/-- The derivative of a classical quantile is the reciprocal positive
density at that quantile. -/
theorem hasDerivAt_classicalSpectralLocation_cdf {F : ℝ → ℝ}
    (hF : Continuous F) (hMono : Monotone F) {lo hi x d : ℝ}
    (hStrict : StrictMonoOn F (Ioo lo hi)) (hx : x ∈ Ioo lo hi)
    (hd : d ≠ 0) (hD : HasDerivAt F d x) :
    HasDerivAt (classicalSpectralLocation F) d⁻¹ (F x) := by
  have hQ := classicalSpectralLocation_cdf_of_strictMonoOn hMono hStrict hx
  apply HasDerivAt.of_local_left_inverse
    (continuousAt_classicalSpectralLocation_cdf_of_strictMonoOn hF hMono hStrict hx)
    (by simpa only [hQ] using hD) hd
  let u := (lo+x)/2
  let v := (x+hi)/2
  have hu : u ∈ Ioo lo hi := ⟨by unfold u; linarith only [hx.1],
    by unfold u; linarith only [hx.1,hx.2]⟩
  have hv : v ∈ Ioo lo hi := ⟨by unfold v; linarith only [hx.1,hx.2],
    by unfold v; linarith only [hx.2]⟩
  have hux : u < x := by unfold u; linarith only [hx.1]
  have hxv : x < v := by unfold v; linarith only [hx.2]
  have hI := Ioo_mem_nhds (hStrict hu hx hux) (hStrict hx hv hxv)
  exact Filter.mem_of_superset hI fun _ hq =>
    (classicalSpectralLocation_between hF hMono hStrict hu hv (hux.trans hxv).le hq).2

/-- The physical label convention rescales the inverse derivative by (1/N). -/
theorem hasDerivAt_classicalSpectralLocation_label {F : ℝ → ℝ}
    (hF : Continuous F) (hMono : Monotone F) {lo hi x y d N p : ℝ}
    (hStrict : StrictMonoOn F (Ioo lo hi)) (hx : x ∈ Ioo lo hi)
    (hd : d ≠ 0) (hD : HasDerivAt F d x) (hRank : F x = (y+p)/N) :
    HasDerivAt (fun label : ℝ => classicalSpectralLocation F ((label+p)/N)) ((N*d)⁻¹) y := by
  have hInv := hasDerivAt_classicalSpectralLocation_cdf hF hMono hStrict hx hd hD
  have hRankD : HasDerivAt (fun label : ℝ => (label+p)/N) N⁻¹ y := by
    simpa only [id_eq,one_div] using ((hasDerivAt_id y).add_const p).div_const N
  rw [hRank] at hInv
  simpa only [Function.comp_def,mul_comm d⁻¹ N⁻¹,mul_inv] using hInv.comp y hRankD

end LevyProbe
