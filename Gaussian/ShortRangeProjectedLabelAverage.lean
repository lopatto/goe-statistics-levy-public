module

public import Gaussian.ShortRangeLabelBochnerFTC
public import Gaussian.ShortRangeRankTimeProjection

/-! Fixed-label kernel errors give an endpoint event uniform on the observed rank and time window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped unitInterval Interval NNReal ENNReal

namespace LevyProbe

/-- The compact path label FTC and the fixed-label estimate imply one high
probability endpoint comparison, uniformly in the chosen ranks and times.
Exceptional label events may vary with the label and need not have a
simultaneous good intersection. -/
theorem measure_shortRangeProjectedLabelEndpoint_error_le_of_sections
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {T : ℝ} {K ι : Type*} [MetricSpace K] [CompactSpace K] [Fintype ι]
    (τ : C(K,Icc (0:ℝ) T)) (rank : ι → Fin n)
    {G : Ω × I → DysonWindowPath n T} {D : Ω × ℝ → DysonWindowPath n T} (hD : Measurable D)
    {target : Ω → C(K,ι → ℝ)} (hTarget : Measurable target)
    {S : Ω → Set I} {L : Ω → ℝ≥0} (good : Set Ω) {ε₀ ε : ℝ≥0∞} (hGood : P goodᶜ ≤ ε₀)
    {error slack M : ℝ} (hError : 0 ≤ error) (hSlack : 0 < slack) (hM : 0 < M)
    (hData : ∀ ω ∈ good,
      LipschitzWith (L ω) (fun a : I => G (ω,a)) ∧ (∀ᵐ a : I, a ∈ S ω) ∧
      (∀ a ∈ S ω, a.val ∈ Ioo (0:ℝ) 1 →
        HasDerivAt (fun b : ℝ => G (ω,projIcc 0 1 zero_le_one b)) (D (ω,a.val)) a.val) ∧
      (∀ t i, ∫ a in (0:ℝ)..1, D (ω,a) t i = G (ω,1) t i-G (ω,0) t i) ∧
      (L ω:ℝ)+‖target ω‖ ≤ M)
    (sectionGood : I → Set Ω) (hProb : ∀ a : I, P (sectionGood a)ᶜ ≤ ε)
    (hBound : ∀ a : I, a.val ∈ Ioo (0:ℝ) 1 → ∀ ω ∈ sectionGood a, ∀ t i,
      |D (ω,a.val) (τ t) (rank i)-target ω t i| ≤ error) :
    P {ω | error+slack < ‖shortRangeRankTimeProjection τ rank (G (ω,1)-G (ω,0))-target ω‖} ≤
      ε₀+ε/ENNReal.ofReal (slack/M) := by
  let observe := shortRangeRankTimeProjection τ rank
  let d (u : Ω × ℝ) := observe (D u)
  let v (ω : Ω) := observe (G (ω,1)-G (ω,0))
  have hd : Measurable d := observe.continuous.measurable.comp hD
  have hWhole (ω : Ω) (hω : ω ∈ good) :
      (∀ᵐ a : I, ‖D (ω,a.val)‖ ≤ L ω) ∧
      IntervalIntegrable (fun a => D (ω,a)) volume 0 1 ∧
      (∫ a in (0:ℝ)..1, D (ω,a)) = G (ω,1)-G (ω,0) := by
    obtain ⟨hLip,hFull,hDif,hFTC,_⟩ := hData ω hω
    have hDω : Measurable (fun a : ℝ => D (ω,a)) := hD.comp (measurable_const.prodMk measurable_id)
    exact shortRangeLabelBochnerFTC_of_safe_labels (Y:=fun a : I => G (ω,a))
      (D:=fun a : ℝ => D (ω,a)) (S:=S ω) (L:=L ω) hLip hDω hFull hDif hFTC
  have hI (ω : Ω) (hω : ω ∈ good) : IntervalIntegrable (fun a => d (ω,a)) volume 0 1 ∧
      (∫ a in (0:ℝ)..1, d (ω,a)) = v ω := by
    obtain ⟨_,hi,he⟩ := hWhole ω hω
    refine ⟨⟨observe.integrable_comp hi.1,observe.integrable_comp hi.2⟩,?_⟩
    rw [show (∫ a in (0:ℝ)..1, d (ω,a)) = observe (∫ a in (0:ℝ)..1, D (ω,a)) from
      observe.intervalIntegral_comp_comm hi,he]
  have hGlobal (ω : Ω) (hω : ω ∈ good) : ∀ᵐ a : I, ‖d (ω,a.val)-target ω‖ ≤ M := by
    filter_upwards [(hWhole ω hω).1] with a ha
    calc
      _ ≤ ‖d (ω,a.val)‖+‖target ω‖ := norm_sub_le _ _
      _ ≤ (L ω:ℝ)+‖target ω‖ := add_le_add
        ((norm_shortRangeRankTimeProjection_apply_le τ rank (D (ω,a.val))).trans ha) le_rfl
      _ ≤ _ := (hData ω hω).2.2.2.2
  have hSect (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) : P {ω | error < ‖d (ω,a)-target ω‖} ≤ ε := by
    let b : I := ⟨a,Ioo_subset_Icc_self ha⟩
    refine (measure_mono ?_).trans (hProb b)
    intro ω hw hb
    have hNorm : ‖d (ω,a)-target ω‖ ≤ error := by
      apply (ContinuousMap.norm_le _ hError).2
      intro t
      apply (pi_norm_le_iff_of_nonneg hError).2
      intro i
      rw [Real.norm_eq_abs,ContinuousMap.sub_apply,Pi.sub_apply]
      exact hBound b ha ω hb t i
    exact (not_lt_of_ge hNorm) hw
  exact measure_shortRangeLabelEndpoint_error_le_of_sections P hd hTarget good hGood hError hSlack hM
    hI hGlobal hSect

end LevyProbe
