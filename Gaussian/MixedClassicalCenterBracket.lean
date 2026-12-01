module

public import Gaussian.ClassicalQuantileInverse
public import Gaussian.SpectralMeasureBulkCDFTimeModulus

/-! The fixed full rank stays in the common mixed bulk window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- A local lower cumulative slope places the actual threshold inverse in
the window and gives both its exact mass and a bound on its spatial offset. -/
theorem classicalSpectralLocation_local_rank_of_slope
    {F : ℝ → ℝ} {z R c p : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hMono : Monotone F) (hC : ContinuousOn F (Icc (z-R) (z+R)))
    (hGrow : ∀ x ∈ Icc (z-R) (z+R), ∀ y ∈ Icc (z-R) (z+R), x ≤ y →
      c*(y-x) ≤ F y-F x)
    (hp : |p-F z| < c*R) :
    let γ := classicalSpectralLocation F p
    γ ∈ Ioo (z-R) (z+R) ∧ F γ = p ∧ |γ-z| ≤ |p-F z|/c := by
  intro γ
  let J := Icc (z-R) (z+R)
  have hz : z ∈ J := ⟨sub_le_self _ hR.le,le_add_of_nonneg_right hR.le⟩
  have hEnds : z-R ≤ z+R := hz.1.trans hz.2
  have hL : F (z-R) < p := by
    have h := hGrow (z-R) (left_mem_Icc.mpr hEnds) z hz hz.1
    rw [sub_sub_cancel] at h
    linarith only [h,hp,neg_le_abs (p-F z)]
  have hU : p < F (z+R) := by
    have h := hGrow z hz (z+R) (right_mem_Icc.mpr hEnds) hz.2
    rw [add_sub_cancel_left] at h
    linarith only [h,hp,le_abs_self (p-F z)]
  obtain ⟨x,hx,hRank⟩ := intermediate_value_Icc hEnds hC ⟨hL.le,hU.le⟩
  have hx' : x ∈ Ioo (z-R) (z+R) := by
    refine ⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩
    · intro h
      exact hL.ne (by simpa only [h] using hRank)
    · intro h
      exact hU.ne (by simpa only [h] using hRank.symm)
  have hS : StrictMonoOn F (Ioo (z-R) (z+R)) := by
    intro a ha b hb hab
    exact sub_pos.mp ((mul_pos hc (sub_pos.mpr hab)).trans_le
      (hGrow a (Ioo_subset_Icc_self ha) b (Ioo_subset_Icc_self hb) hab.le))
  have hEq : γ = x := by
    change classicalSpectralLocation F p = x
    rw [← hRank]
    exact classicalSpectralLocation_cdf_of_strictMonoOn hMono hS hx'
  rw [hEq]
  refine ⟨hx',hRank,(le_div_iff₀ hc).mpr ?_⟩
  rw [mul_comm]
  rcases le_total z x with hzx | hxz
  · rw [abs_of_nonneg (sub_nonneg.mpr hzx),← hRank]
    exact (hGrow z hz x hx hzx).trans (le_abs_self _)
  · rw [abs_sub_comm x z,abs_of_nonneg (sub_nonneg.mpr hxz),← hRank,abs_sub_comm]
    exact (hGrow x hx z hz hxz).trans (le_abs_self _)

/-- The mixed free law's actual classical ranks remain near the initial
bulk center. This applies to finite signed offsets from the initial full
left mass and includes the exact zero-time center. -/
theorem mixedClassicalLocation_mem_Ioo_and_rank_near_initial
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T B E R c q : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hR : 0 < R) (hc : 0 < c) (hAtom : μ {E} = 0)
    {F : ℝ → ℝ → ℝ} {m : ℝ → ℂ} (hC : ContinuousOn m (Ioc 0 T))
    (hM : ∀ t ∈ Ioc 0 T, 0 < (m t).im ∧ (m t).im/Real.pi ≤ B ∧
      spectralMeasureStieltjes μ ((E : ℂ)+(t : ℂ)*m t) = m t)
    (hRep : ∀ t ∈ Icc 0 T, F t E = spectralMeasureFreeCDFAt μ t (E : ℂ) (m t))
    (hMono : ∀ t ∈ Icc 0 T, Monotone (F t))
    (hCont : ∀ t ∈ Icc 0 T, ContinuousOn (F t) (Icc (E-R) (E+R)))
    (hGrow : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (E-R) (E+R), ∀ y ∈ Icc (E-R) (E+R), x ≤ y →
      c*(y-x) ≤ F t y-F t x)
    (hScale : |q|+2*B*Real.sqrt T < c*R) :
    let p := μ.real (Iic E)
    let γ := fun t => classicalSpectralLocation (F t) (p+q)
    (∀ t ∈ Icc 0 T, γ t ∈ Ioo (E-R) (E+R) ∧ F t (γ t) = p+q ∧
      |γ t-E| ≤ (|q|+2*B*Real.sqrt t)/c) ∧
    (q = 0 → γ 0 = E ∧ Tendsto γ (𝓝[Ioc 0 T] 0) (𝓝 E)) := by
  intro p γ
  have hFor (t : ℝ) (ht : t ∈ Icc 0 T) : γ t ∈ Ioo (E-R) (E+R) ∧ F t (γ t) = p+q ∧
      |γ t-E| ≤ (|q|+2*B*Real.sqrt t)/c := by
    have hDrift : |F t E-p| ≤ 2*B*Real.sqrt t := by
      rw [hRep t ht]
      exact abs_spectralMeasureFreeCDFAt_time_sub_initial_le μ hT hB hAtom hC hM ht
    have hRankOffset : |p+q-F t E| ≤ |q|+2*B*Real.sqrt t := by
      have he : p+q-F t E = q+(p-F t E) := by ring
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub_comm p (F t E)).trans_le hDrift))
    have hClose : |p+q-F t E| < c*R := hRankOffset.trans_lt
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity))).trans_lt hScale)
    obtain ⟨hWin,hRank,hDist⟩ := classicalSpectralLocation_local_rank_of_slope hR hc
      (hMono t ht) (hCont t ht) (hGrow t ht) hClose
    exact ⟨hWin,hRank,hDist.trans (div_le_div_of_nonneg_right hRankOffset hc.le)⟩
  refine ⟨hFor,?_⟩
  intro hq
  have h0 := (hFor 0 ⟨le_rfl,hT⟩).2.2
  rw [hq,abs_zero,Real.sqrt_zero,mul_zero,add_zero,zero_div,abs_nonpos_iff] at h0
  refine ⟨sub_eq_zero.mp h0,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  have hTime : Tendsto (fun t : ℝ => Real.sqrt t) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioc (0 : ℝ) T))
  have hRate : Tendsto (fun t : ℝ => (2*B*Real.sqrt t)/c) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_div] using (hTime.const_mul (2*B)).div_const c
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hRate
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [hq,abs_zero,zero_add] using (hFor t (Ioc_subset_Icc_self ht)).2.2

end LevyProbe
