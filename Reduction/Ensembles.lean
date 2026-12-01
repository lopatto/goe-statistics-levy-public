module

public import CanonicalDefinitions
public import Mathlib.Probability.Independence.Basic

/-! The product-law realization and the actual removal/GOE coupling used in Section 3. -/

@[expose] public section

noncomputable section

namespace LevyProbe
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- `momentassumption`: the distribution of any measurable independent upper array.
There is no hypothesis relating the realization spaces at different sizes. -/
theorem independentUpperLaw {α : ℝ} (law : EntryLaw α) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : UpperIndex n → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hIndep : iIndepFun X μ)
    (hLaw : ∀ i, μ.map (X i) = scaledEntryLaw law n) :
    μ.map (fun ω i => X i ω) = levySequence law n := by
  rw [hIndep.map_fun_eq_pi_map hX, levySequence]
  congr 1
  funext i
  exact hLaw i

/-- `momentassumption`: the common scaled entry law has mass one. -/
instance scaledEntryProbability {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    IsProbabilityMeasure (scaledEntryLaw law n) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  unfold scaledEntryLaw
  infer_instance

/-- `momentassumption`: each upper-array law has mass one. -/
instance levyProbability {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    IsProbabilityMeasure (levySequence law n) := Measure.pi.instIsProbabilityMeasure _

/-- `vmatrix`: the GOE upper array also has mass one. -/
instance goeProbability (n : ℕ) : IsProbabilityMeasure (goe n) := by
  unfold goe
  exact @Measure.pi.instIsProbabilityMeasure _ _ _ _ _
    (fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _)

/-- `alphanurho`: cutoff relations used throughout the proof. -/
structure Cutoffs (α : ℝ) where
  b : ℝ
  ν : ℝ
  ρ : ℝ
  b_pos : 0 < b
  ν_eq : ν = 1 / α - b
  ρ_pos : 0 < ρ
  ρ_lt_ν : ρ < ν
  ν_lt_half : ν < 1 / 2
  ν_lower : 1 / (4 - α) < ν
  ν_upper : ν < 1 / (4 - 2 * α)
  ρ_gap : α * ρ < (2 - α) * ν

/-- `alphanurho`: there is an admissible triple for every exponent in the manuscript. -/
theorem exists_cutoffs {α : ℝ} (ha : 0 < α) (hb : α < 2) : Nonempty (Cutoffs α) := by
  have hα₄ : 0 < 4 - α := by linarith
  have hα₂ : 0 < 4 - 2 * α := by linarith
  have hmin : 1 / (4 - α) < min (1 / 2) (1 / (4 - 2 * α)) := by
    rw [lt_min_iff]
    constructor <;> apply one_div_lt_one_div_of_lt <;> linarith
  obtain ⟨ν, hlow, hhi⟩ := exists_between hmin
  have hν : 0 < ν := (one_div_pos.mpr hα₄).trans hlow
  have hhalf : ν < 1 / 2 := hhi.trans_le (min_le_left ..)
  let ρ := min ν ((2 - α) * ν / α) / 2
  have hgap : 0 < (2 - α) * ν / α := by positivity
  have hρ : 0 < ρ := div_pos (lt_min hν hgap) (by norm_num)
  have hρ_min : ρ < min ν ((2 - α) * ν / α) := by
    dsimp [ρ]
    linarith [lt_min hν hgap]
  refine ⟨⟨1 / α - ν, ν, ρ, ?_, by ring, hρ, hρ_min.trans_le (min_le_left ..),
    hhalf, hlow, hhi.trans_le (min_le_right ..), ?_⟩⟩
  · exact sub_pos.mpr (hhalf.trans (one_div_lt_one_div_of_lt ha hb))
  · rw [mul_comm α ρ]
    exact (lt_div_iff₀ ha).mp (hρ_min.trans_le (min_le_right ..))

/-- `partialstable`, `abremovedmatrix`: remove the strictly small entries. -/
def removed {α : ℝ} (p : Cutoffs α) {n : ℕ} (x : UpperEntries n) : UpperEntries n :=
  fun i => if Real.rpow n (-p.ν) ≤ |x i| then x i else 0

/-- `abremovedmatrix`: the pushforward of the manuscript removal coupling. -/
def removedLaw {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) :
    Measure (UpperEntries n) :=
  (levySequence law n).map (removed p)

/-- `t`: the denominator uses the larger strict cutoff. It is positive for large sizes. -/
def gaussianTime {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) : ℝ :=
  let μ := scaledEntryLaw law n
  (n : ℝ) * (∫ x in {x : ℝ | |x| < Real.rpow n (-p.ν)}, x ^ 2 ∂μ) /
    (μ {x : ℝ | |x| < Real.rpow n (-p.ρ)}).toReal

/-- `vmatrix`: a deterministic start with independent GOE noise at variance time `s`. -/
def gaussianFrom {n : ℕ} (start : UpperEntries n) (s : ℝ) : Measure (UpperEntries n) :=
  (goe n).map fun w i => start i + Real.sqrt s * w i

/-- `hsumabc`: use the observed upper entries and an independent GOE array. -/
def jointWithGOE {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    Measure (UpperEntries n × UpperEntries n) :=
  (levySequence law n).prod (goe n)

/-- `gvcompare`: interpolate between the noisy removal and the unremoved matrix. -/
def interpolate {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (γ : ℝ) (xw : UpperEntries n × UpperEntries n) : UpperEntries n :=
  fun i => removed p xw.1 i + γ * (xw.1 i - removed p xw.1 i) +
    Real.sqrt (1 - γ ^ 2) * Real.sqrt (gaussianTime p law n) * xw.2 i

/-- `vmatrix`: the perturbed removal matrix has the distribution at interpolation time zero. -/
def perturbedLaw {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) :
    Measure (UpperEntries n) :=
  (jointWithGOE law n).map (interpolate p law 0)

/-- `gvcompare`: the endpoint at one is the original upper array. -/
theorem interpolate_one {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (xw : UpperEntries n × UpperEntries n) : interpolate p law 1 xw = xw.1 := by
  funext i
  simp [interpolate]

/-- `chipsi`: the exact upper-triangular large-field label, taking equality on the large side. -/
def labelClass {α : ℝ} (p : Cutoffs α) {n : ℕ} (label : UpperIndex n → Bool) :
    Set (UpperEntries n × UpperEntries n) :=
  {xw | ∀ i, label i = decide (Real.rpow n (-p.ρ) ≤ |xw.1 i|)}

/-- `gvcompare`: conditional law on a finite label event of positive probability. -/
def conditionalLabelLaw {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (label : UpperIndex n → Bool) : Measure (UpperEntries n × UpperEntries n) :=
  let μ := jointWithGOE law n
  (μ (labelClass p label))⁻¹ • μ.restrict (labelClass p label)

/-- `abremovedmatrix`: the cutoff map is Borel, including its exact endpoints. -/
@[fun_prop] theorem measurable_removed {α : ℝ} (p : Cutoffs α) (n : ℕ) :
    Measurable (removed p : UpperEntries n → UpperEntries n) := by
  apply measurable_pi_iff.mpr
  intro i
  have hf : Measurable (fun x : UpperEntries n => x i) := measurable_pi_apply i
  have hAbs : Measurable (fun x : UpperEntries n => |x i|) :=
    (continuous_abs.comp (continuous_apply i)).measurable
  exact Measurable.ite (measurableSet_le measurable_const hAbs) hf measurable_const

/-- `abremovedmatrix`: the pushforward has mass one. -/
instance removedProbability {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) :
    IsProbabilityMeasure (removedLaw p law n) := by
  unfold removedLaw
  infer_instance

/-- `gvcompare`: the entrywise interpolation map is Borel at fixed parameter. -/
@[fun_prop] theorem measurable_interpolate {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    (n : ℕ) (γ : ℝ) :
    Measurable (interpolate p law γ : UpperEntries n × UpperEntries n → UpperEntries n) := by
  unfold interpolate
  apply measurable_pi_iff.mpr
  intro i
  have hv : Measurable (fun x : UpperEntries n => x i) := measurable_pi_apply i
  have hF : Measurable (Prod.fst : UpperEntries n × UpperEntries n → UpperEntries n) :=
    measurable_fst
  have hS : Measurable (Prod.snd : UpperEntries n × UpperEntries n → UpperEntries n) :=
    measurable_snd
  have hR := hv.comp ((measurable_removed p n).comp hF)
  have hX := hv.comp hF
  have hW := hv.comp hS
  exact (hR.add ((hX.sub hR).const_mul γ)).add (hW.const_mul _)

/-- `hsumabc`: the joint law of the input and its independent GOE has mass one. -/
instance jointWithGOEProbability {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    IsProbabilityMeasure (jointWithGOE law n) := by
  unfold jointWithGOE
  infer_instance

/-- `vmatrix`: the noisy removal law has mass one. -/
instance perturbedProbability {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) (n : ℕ) :
    IsProbabilityMeasure (perturbedLaw p law n) := by
  unfold perturbedLaw
  infer_instance

/-- `gvcompare`: the original sample is the first marginal of the joint interpolation law. -/
theorem jointWithGOE_map_fst {α : ℝ} (law : EntryLaw α) (n : ℕ) :
    (jointWithGOE law n).map Prod.fst = levySequence law n := by
  rw [jointWithGOE, Measure.map_fst_prod, measure_univ, one_smul]

end LevyProbe
