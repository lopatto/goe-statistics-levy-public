module

public import Gaussian.SpectralCenterMeasurableRoot
public import Gaussian.SpectralMeasurePoissonMass
public import Gaussian.SpectralMeasureRealUniqueness

/-! A fixed positive-time physical bulk rank and its Stieltjes rate are measurable. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology

namespace LevyProbe

/-- A compact real search interval strictly inside a positive-height bulk band
contains a unique root at each admissible prescribed cumulative level. The
selected real center and transform are jointly Borel in the transport and level. -/
theorem exists_measurable_spectralBulkCenter
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {ψ : Ω × X → ℝ} (hψ : Measurable ψ)
    {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : 0 < c)
    {ℓ : Ω → ℝ} (hℓ : Measurable ℓ)
    {L U lower upper : ℝ} (hLU : L ≤ U) (hL : lower < L) (hU : U < upper)
    (E : Ω → ℝ) (M : Ω → ℝ → ℂ) :
    let μ (ω : Ω) := ν.map (fun x => ψ (ω,x))
    ∃ F : Ω → ℝ × ℂ, Measurable F ∧ ∀ ω,
      E ω ∈ Icc L U → ContinuousOn (M ω) (Ioo lower upper) →
      (∀ e ∈ Ioo lower upper, c ≤ (M ω e).im ∧
        spectralMeasureStieltjes (μ ω) ((e:ℂ)+(t:ℂ)*M ω e) = M ω e) →
      spectralMeasureFreeCDFAt (μ ω) t (E ω:ℂ) (M ω (E ω)) = ℓ ω →
      F ω = (E ω,M ω (E ω)) := by
  intro μ
  let r := c+Real.sqrt t⁻¹
  let S := Metric.closedBall (0:ℂ) r ∩ {z : ℂ | c ≤ z.im}
  have hSC : IsCompact S := (isCompact_closedBall (0:ℂ) r).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  let _ : CompactSpace S := isCompact_iff_compactSpace.1 hSC
  let _ : Nonempty S := by
    refine ⟨⟨(c:ℂ)*Complex.I,?_⟩⟩
    constructor
    · rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hc,Complex.norm_I,mul_one]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    · change c ≤ ((c:ℂ)*Complex.I).im
      simp [Complex.mul_im]
  let _ : Nonempty (Icc L U) := ⟨⟨L,left_mem_Icc.2 hLU⟩⟩
  let K := Icc L U × S
  let energy (z : K) := z.1.val
  let transform (z : K) := z.2.val
  have heC : Continuous energy := continuous_subtype_val.comp continuous_fst
  have hmC : Continuous transform := continuous_subtype_val.comp continuous_snd
  obtain ⟨q,hq,hRoot⟩ := exists_measurable_spectralCenter_of_compact_root ν hψ
    (t:=fun _ => t) measurable_const (fun _ => ht) hℓ heC hmC
    (fun z : K => hc.trans_le z.2.property.2)
  refine ⟨fun ω => (energy (q ω),transform (q ω)),
    (heC.measurable.prodMk hmC.measurable).comp hq,?_⟩
  intro ω hE hMC hBranch hRank
  have hψω : Measurable (fun x : X => ψ (ω,x)) := hψ.comp (measurable_const.prodMk measurable_id)
  let _ : IsProbabilityMeasure (μ ω) := (Measure.isProbabilityMeasure_map_iff hψω.aemeasurable).2 inferInstance
  have hInside (e : ℝ) (he : e ∈ Icc L U) : e ∈ Ioo lower upper :=
    ⟨hL.trans_le he.1,he.2.trans_lt hU⟩
  have hE' := hInside (E ω) hE
  have hS' : M ω (E ω) ∈ S := by
    refine ⟨?_,(hBranch _ hE').1⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    have hSq := sq_norm_subordination_le_inv_time (μ ω) ht
      (z:=(E ω:ℂ)) (by simp) (hc.trans_le (hBranch _ hE').1) (hBranch _ hE').2
    have hs : ‖M ω (E ω)‖ ≤ Real.sqrt t⁻¹ := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      rwa [Real.sq_sqrt (inv_nonneg.2 ht.le)]
    exact hs.trans (le_add_of_nonneg_left hc.le)
  let z : K := (⟨E ω,hE⟩,⟨M ω (E ω),hS'⟩)
  let H (e : ℝ) := spectralMeasureFreeCDFAt (μ ω) t (e:ℂ) (M ω e)
  have hDeriv (e : ℝ) (he : e ∈ Ioo lower upper) :
      HasDerivAt H ((M ω e).im/Real.pi) e := by
    apply hasDerivAt_spectralMeasureFreeCDFAt_real (μ ω) he (isOpen_Ioo.mem_nhds he) ht (hMC e he)
    · rw [Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,zero_add]
      exact mul_pos ht (hc.trans_le (hBranch e he).1)
    · intro u hu
      exact (hBranch u hu).2.symm
  have hStrict : StrictMonoOn H (Ioo lower upper) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo lower upper)
    · exact fun e he => (hDeriv e he).continuousAt.continuousWithinAt
    · intro e he
      have he' := interior_subset he
      rw [(hDeriv e he').deriv]
      exact div_pos (hc.trans_le (hBranch e he').1) Real.pi_pos
  have hEq : q ω = z := by
    apply hRoot ω z ⟨(hBranch _ hE').2,hRank⟩
    intro z' hz'
    have hE'' := hInside (energy z') z'.1.property
    have hV : transform z' = M ω (energy z') :=
      subordination_eq_of_positive_internal_height (μ ω) (by simp) ht
        (hc.trans_le z'.2.property.2) (hc.trans_le (hBranch _ hE'').1) hz'.1 (hBranch _ hE'').2
    have hLvl := hz'.2
    change spectralMeasureFreeCDFAt (μ ω) t (energy z':ℂ) (transform z') = ℓ ω at hLvl
    rw [hV] at hLvl
    have hEv : energy z' = E ω := hStrict.injOn hE'' hE' (hLvl.trans hRank.symm)
    exact Prod.ext (Subtype.ext hEv) (Subtype.ext (hV.trans (congrArg (M ω) hEv)))
  change (energy (q ω),transform (q ω)) = _
  rw [hEq]

end LevyProbe
