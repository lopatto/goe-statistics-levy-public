module

public import Gaussian.DysonPaddedTraceTrack
public import Gaussian.DysonCoarsePathSupport

/-! A measured coarse path-support event on the actual compact padded carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

/-- On one measurable event of arbitrarily high probability, every
normalized padded label has ordered paths and moves at most a polynomial
distance from its actual start. This uses the true compact time horizon. -/
theorem eventually_normalizedTraceTrack_polynomialSupport (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure (DysonPaddedBrownianSamples n)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}
    (R : DysonPaddedPairWindow P Q 1 center outer gap d) (e : Bool → ℝ),
      let M := ((2*n+1:ℕ):ℝ)
      let X := normalizedStartPair (center:=center) (outer:=outer) (gap:=gap) (d:=d) e
      let D₀ (α : ℝ) (ω : Ω × DysonPaddedBrownianSamples n) :=
        affineSpectralPosition (X false ω) (X true ω-X false ω) α
      ∃ good : Set (Ω × DysonPaddedBrownianSamples n), MeasurableSet good ∧
        (P.prod Q).real goodᶜ ≤ M^(-D) ∧
        ∀ ω ∈ good, ∀ α ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) (1/4),
          Monotone (R.normalizedTraceTrack e ω α t) ∧
          ∀ j, |R.normalizedTraceTrack e ω α t j-D₀ α ω j| ≤ 8*M^3 := by
  have hM : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  filter_upwards [(hM.eventually (eventually_measureReal_dyson_compactInterval_displacement_bad_le D)),
    eventually_ge_atTop (1:ℕ)] with n hCell hn
  intro Ω _ P Q _ _ center outer gap d R e M X D₀
  let S := DysonPaddedBrownianSamples n
  let A := Icc (0:ℝ) 1
  let P' := P.prod Q
  let H := normalizedHorizon n 1
  let σ := Real.sqrt (2/M)
  let Z (a : A) (ω : Ω × S) := R.normalizedTraceTrack e ω a.val
  obtain ⟨W,hW,_,hGraph⟩ := R.exists_normalizedTraceTrack_commonBrownian e
  have hM₂ : 2 ≤ M := by dsimp [M]; exact_mod_cast (by omega : 2 ≤ 2*n+1)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ₁ : σ ≤ 1 := by
    unfold σ
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by
      rw [one_pow]
      exact (div_le_one ((by norm_num : (0:ℝ)<2).trans_le hM₂)).2 hM₂⟩
  have hH : (1:ℝ)/4 ≤ H := by
    dsimp only [H]
    rw [normalizedHorizon_eq,NNReal.coe_one,mul_one]
    exact (by norm_num : (1:ℝ)/4 ≤ 1/2).trans (dysonPaddedEnergyScale_bounds n).1
  let F := {ω : Ω × S | ∃ a : A, ∃ t ∈ Icc (0:ℝ) (1/4), ∃ j,
    8*M^3 < |Z a ω t j-Z a ω 0 j|}
  have hGraph' : ∀ᵐ ω ∂P', ∀ a : A, DysonPathOn H (fun t i => σ*W i t.toNNReal ω) (Z a ω) :=
    hGraph.mono fun ω hω a => (hω a).2
  let T : ℝ≥0 := ⟨1/4,by norm_num⟩
  have hT : 0 < T := by change (0:ℝ)<1/4; norm_num
  have hT₁ : T ≤ 1 := by change (1:ℝ)/4≤1; norm_num
  have hF : P'.real F ≤ M^(-D) := hCell hW (T:=T) hT hT₁ hH hσ hσ₁ hGraph'
  let G := {ω : Ω × S | ∀ a : A, Z a ω 0 = D₀ a.val ω ∧
    DysonPathOn H (fun t i => σ*W i t.toNNReal ω) (Z a ω)}
  have hGood : ∀ᵐ ω ∂P', ω ∈ G := hGraph
  let bad := toMeasurable P' (F ∪ Gᶜ)
  let good := badᶜ
  have hBad : P'.real bad ≤ M^(-D) := by
    change (P' (toMeasurable P' (F ∪ Gᶜ))).toReal ≤ _
    rw [measure_toMeasurable]
    exact (measureReal_union_le F Gᶜ).trans (by
      have hz : P' Gᶜ = 0 := ae_iff.1 hGood
      simpa only [Measure.real,hz,ENNReal.toReal_zero,add_zero] using hF)
  refine ⟨good,(measurableSet_toMeasurable _ _).compl,by simpa only [good,compl_compl] using hBad,?_⟩
  intro ω hω α hα t ht
  have hOutside : ω ∉ F ∪ Gᶜ := fun h => hω (subset_toMeasurable _ _ h)
  have hωF : ω ∉ F := fun h => hOutside (Or.inl h)
  have hωG : ω ∈ G := by by_contra h; exact hOutside (Or.inr h)
  let a : A := ⟨α,hα⟩
  have hG := hωG a
  have hSort := (hG.2.strictMono t ⟨ht.1,ht.2.trans hH⟩).monotone
  refine ⟨hSort,?_⟩
  intro j
  rw [← congrFun hG.1 j]
  exact le_of_not_gt fun h => hωF ⟨a,t,ht,j,h⟩

end DysonPaddedPairWindow
end LevyProbe
