module

public import Gaussian.ShortRangeLabelEndpointApproximation
public import Gaussian.ShortRangeAveragedEvent

/-! The exact label FTC carries fixed-label probability estimates to the endpoint difference. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval Interval NNReal ENNReal

namespace LevyProbe

/-- The compact-path derivative is bounded on every differentiable interior label
by the family's Lipschitz constant. -/
theorem norm_shortRangeLabelDerivative_le_of_lipschitz {n : ℕ} {T : ℝ}
    {Y : I → DysonWindowPath n T} {L : ℝ≥0} (hY : LipschitzWith L Y)
    {a : I} (ha : a.val ∈ Ioo (0:ℝ) 1) {D : DysonWindowPath n T}
    (hD : HasDerivAt (fun b : ℝ => Y (projIcc 0 1 zero_le_one b)) D a.val) : ‖D‖ ≤ L := by
  let q := projIcc (0:ℝ) 1 zero_le_one
  have hLip : LipschitzOnWith L (fun b : ℝ => Y (q b)) (Icc 0 1) := by
    apply lipschitzOnWith_iff_dist_le_mul.2
    intro u hu v hv
    have he : dist (q u) (q v) = dist u v := by
      rw [show q u = ⟨u,hu⟩ from projIcc_of_mem _ hu,
        show q v = ⟨v,hv⟩ from projIcc_of_mem _ hv]
      rfl
    simpa only [he] using hY.dist_le_mul (q u) (q v)
  have h := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ha.1 ha.2) hLip
  rwa [hD.deriv] at h

/-- `universalityperturbation2`: LSY's fixed-label probability estimate can be
integrated through the label FTC. A common bound for almost every label suffices,
and the endpoint labels carry no derivative hypothesis. -/
theorem measure_shortRangeLabelEndpoint_error_le_of_sections
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {D : Ω × ℝ → E} (hD : Measurable D) {target : Ω → E} (hTarget : Measurable target)
    {v : Ω → E} (good : Set Ω) {ε₀ ε : ℝ≥0∞} (hGood : P goodᶜ ≤ ε₀)
    {error slack M : ℝ} (hError : 0 ≤ error) (hSlack : 0 < slack) (hM : 0 < M)
    (hFTC : ∀ ω ∈ good, IntervalIntegrable (fun a => D (ω,a)) volume 0 1 ∧
      ∫ a in (0:ℝ)..1, D (ω,a) = v ω)
    (hGlobal : ∀ ω ∈ good, ∀ᵐ a : I, ‖D (ω,a.val)-target ω‖ ≤ M)
    (hSection : ∀ a ∈ Ioo (0:ℝ) 1, P {ω | error < ‖D (ω,a)-target ω‖} ≤ ε) :
    P {ω | error+slack < ‖v ω-target ω‖} ≤ ε₀+ε/ENNReal.ofReal (slack/M) := by
  let H (p : I × Ω) := ‖D (p.2,p.1.val)-target p.2‖
  have hH : Measurable H := by
    have hIn : Measurable (fun p : I × Ω => (p.2,p.1.val)) :=
      measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst)
    exact ((hD.comp hIn).sub (hTarget.comp measurable_snd)).norm
  let A : Set (I × Ω) := {p | p.1.val ∈ Ioo (0:ℝ) 1}
  have hA : MeasurableSet A := (measurable_subtype_coe.comp measurable_fst) measurableSet_Ioo
  let X := A.indicator (fun p => min (H p) M)
  let Y (_ : I × Ω) := error
  have hX : Measurable X := (hH.min measurable_const).indicator hA
  have hY : Measurable Y := measurable_const
  have hB (p : I × Ω) : 0 ≤ X p ∧ X p ≤ M := by
    by_cases hp : p ∈ A
    · rw [show X p = min (H p) M from indicator_of_mem hp _]
      exact ⟨le_min (norm_nonneg _) hM.le,min_le_right _ _⟩
    · rw [show X p = 0 from indicator_of_notMem hp _]
      exact ⟨le_rfl,hM.le⟩
  have hIntX (ω : Ω) : Integrable (fun a => X (a,ω)) (volume : Measure I) := by
    apply Integrable.of_bound (hX.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable M
    exact ae_of_all _ fun a => by
      change ‖X (a,ω)‖ ≤ M
      rw [Real.norm_eq_abs,abs_of_nonneg (hB (a,ω)).1]
      exact (hB (a,ω)).2
  have hSect (a : I) : P {ω | Y (a,ω) < X (a,ω)} ≤ ε := by
    by_cases ha : a.val ∈ Ioo (0:ℝ) 1
    · refine (measure_mono ?_).trans (hSection a.val ha)
      intro ω hw
      change error < X (a,ω) at hw
      rw [show X (a,ω) = min (H (a,ω)) M from indicator_of_mem (show (a,ω) ∈ A from ha) _] at hw
      exact hw.trans_le (min_le_left _ _)
    · have hempty : {ω | Y (a,ω) < X (a,ω)} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro ω hw
        change error < X (a,ω) at hw
        rw [show X (a,ω) = 0 from indicator_of_notMem (show (a,ω) ∉ A from ha) _] at hw
        exact (not_lt_of_ge hError) hw
      simp [hempty]
  have hAvg := measure_integral_le_of_section_probability (volume : Measure I) P X Y hX hY univ
    (ε₀:=0) (by simp) hM hSlack (fun ω _ a => (hB (a,ω)).2) (fun _ _ => hError)
    (fun ω _ => hIntX ω) (fun _ _ => integrable_const _) hSect
  have hAvg' : P {ω | error+slack < ∫ a : I, X (a,ω)} ≤ ε/ENNReal.ofReal (slack/M) := by
    simpa only [Y,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,zero_add] using hAvg
  have hOpen : ∀ᵐ a : I, a.val ∈ Ioo (0:ℝ) 1 := by
    have h := ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,← unitInterval.measurePreserving_coe.map_eq] at h
    exact (ae_map_iff unitInterval.measurePreserving_coe.measurable.aemeasurable measurableSet_Ioo).1 h
  have hDom (ω : Ω) (hω : ω ∈ good) : ‖v ω-target ω‖ ≤ ∫ a : I, X (a,ω) := by
    have hae : (fun a : I => X (a,ω)) =ᵐ[volume] fun a => ‖D (ω,a.val)-target ω‖ := by
      filter_upwards [hOpen,hGlobal ω hω] with a ha hBound
      rw [show X (a,ω) = min (H (a,ω)) M from indicator_of_mem (show (a,ω) ∈ A from ha) _,min_eq_left (show H (a,ω) ≤ M from hBound)]
    have hInt := (hFTC ω hω).1
    have hNorm : ‖v ω-target ω‖ ≤ ∫ a in (0:ℝ)..1, ‖D (ω,a)-target ω‖ := by
      have h := intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
        (f:=fun a : ℝ => D (ω,a)-target ω) (zero_le_one : (0:ℝ) ≤ 1)
      rw [intervalIntegral.integral_sub hInt intervalIntegrable_const,(hFTC ω hω).2,
        intervalIntegral.integral_const] at h
      simpa only [sub_zero,one_smul] using h
    have hReal : Measurable (fun a : ℝ => ‖D (ω,a)-target ω‖) :=
      ((hD.comp (measurable_const.prodMk measurable_id)).sub measurable_const).norm
    have hEq : (∫ a : I, ‖D (ω,a.val)-target ω‖) = ∫ a in (0:ℝ)..1, ‖D (ω,a)-target ω‖ := by
      rw [← integral_map unitInterval.measurePreserving_coe.measurable.aemeasurable hReal.aestronglyMeasurable,
        unitInterval.measurePreserving_coe.map_eq,intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rwa [integral_congr_ae hae,hEq]
  have hSub : {ω | error+slack < ‖v ω-target ω‖} ⊆ goodᶜ ∪ {ω | error+slack < ∫ a : I, X (a,ω)} := by
    intro ω hw
    by_cases hω : ω ∈ good
    · exact Set.mem_union_right _ (hw.trans_le (hDom ω hω))
    · exact Set.mem_union_left _ hω
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add hGood hAvg'))

end LevyProbe
