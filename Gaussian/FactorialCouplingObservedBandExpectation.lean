module

public import Gaussian.FactorialCouplingEmbeddedExpectation
public import Gaussian.FactorialTestAscendingLaw

/-! A same-carrier factorial comparison with an explicit number of Fourier tuples. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace LevyProbe

/-- The ordered distinct tuples whose entries all belong to the specified rank band. -/
def orderedFactorialBand {n : ℕ} (k : ℕ) (sites : Finset (Fin n)) : Finset (Fin k ↪ Fin n) :=
  Finset.univ.filter (fun u => ∀ i, u i ∈ sites)

/-- The exact active-site count controls the number of retained ordered tuples. -/
theorem card_orderedFactorialBand_le {n k : ℕ} (sites : Finset (Fin n)) :
    (orderedFactorialBand k sites).card ≤ sites.card^k := by
  let J := orderedFactorialBand k sites
  let f (u : J) (i : Fin k) : sites := ⟨u.1 i,(Finset.mem_filter.mp u.2).2 i⟩
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrArg Subtype.val (congrFun h i)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- If only the active ranks meet the compact support, restricting the
factorial tuples to that band gives an exact equality. -/
theorem sum_orderedFactorialSum_eq_band_of_outside {n k : ℕ} {A : Type*} [AddCommMonoid A]
    (sites : Finset (Fin n)) (x : Fin n → ℝ) {F : (Fin k → ℝ) → A} {S : ℝ}
    (hSupport : ∀ v i, S < |v i| → F v = 0) (hOutside : ∀ i ∉ sites, S < |x i|) :
    (∑ u : Fin k ↪ Fin n, F (fun i => x (u i))) =
      ∑ u ∈ orderedFactorialBand k sites, F (fun i => x (u i)) := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro u _ hu
  have h : ¬∀ i, u i ∈ sites := by simpa only [orderedFactorialBand,Finset.mem_filter,Finset.mem_univ,true_and] using hu
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact hSupport _ i (hOutside _ hi)

/-- An actual common event transfers a localized factorial error to the
expectations, with the original dimensions controlling the complement. -/
theorem norm_integral_orderedFactorialSum_sub_band_le_of_ae_good_bound
    {n m k : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : AEMeasurable x μ) (hy : AEMeasurable y μ)
    (sites : Finset (Fin m)) {F : (Fin k → ℝ) → E} (hF : Continuous F)
    {B a : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) (ha : 0 ≤ a)
    {good : Set Ω} (hGood : MeasurableSet good) :
    let X (p : Ω) := ∑ u : Fin k ↪ Fin n, F (fun i => x p (u i))
    let Y (p : Ω) := ∑ u ∈ orderedFactorialBand k sites, F (fun i => y p (u i))
    (∀ᵐ p ∂μ.restrict good, ‖X p-Y p‖ ≤ a) →
    ‖(∫ p, X p ∂μ)-(∫ p, Y p ∂μ)‖ ≤ a+((n:ℝ)^k+(m:ℝ)^k)*B*μ.real goodᶜ := by
  intro X Y hLocal
  let C := ((n:ℝ)^k+(m:ℝ)^k)*B
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hIntegrable {r : ℕ} (v : Ω → Fin r → ℝ) (hv : AEMeasurable v μ) (u : Fin k ↪ Fin r) :
      Integrable (fun p => F (fun i => v p (u i))) μ := by
    have hTuple : AEMeasurable (fun p i => v p (u i)) μ :=
      AEMeasurable.of_eval fun i => (measurable_pi_apply (u i)).comp_aemeasurable hv
    exact (integrable_const (μ := μ) B).mono'
      (hF.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable hTuple)
      (ae_of_all _ fun _ => hB _)
  have hX : Integrable X μ := integrable_finsetSum _ (fun u _ => hIntegrable x hx u)
  have hY : Integrable Y μ := integrable_finsetSum _ (fun u _ => hIntegrable y hy u)
  have hSites : sites.card ≤ m := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ sites)
  have hCount : (orderedFactorialBand k sites).card ≤ m^k :=
    (card_orderedFactorialBand_le sites).trans (Nat.pow_le_pow_left hSites k)
  have hCard : ((orderedFactorialBand k sites).card:ℝ) ≤ (m:ℝ)^k := by exact_mod_cast hCount
  have hYBound (p : Ω) : ‖Y p‖ ≤ (m:ℝ)^k*B := by
    calc
      _ ≤ ∑ _u ∈ orderedFactorialBand k sites, B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => hB _)
      _ = ((orderedFactorialBand k sites).card:ℝ)*B := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard hB₀
  have hPoint : ∀ᵐ p ∂μ, ‖X p-Y p‖ ≤ a+goodᶜ.indicator (fun _ => C) p := by
    filter_upwards [(ae_restrict_iff'₀ hGood.nullMeasurableSet).mp hLocal] with p hp
    by_cases h : p ∈ good
    · rw [indicator_of_notMem (by simpa only [mem_compl_iff,not_not] using h),add_zero]
      exact hp h
    · rw [indicator_of_mem (show p ∈ goodᶜ from h)]
      have hNorm := (norm_sub_le (X p) (Y p)).trans
        (add_le_add (norm_orderedFactorialSum_le_of_bound hB (x p)) (hYBound p))
      exact (hNorm.trans_eq (by unfold C; ring)).trans (le_add_of_nonneg_left ha)
  have hBad : Integrable (goodᶜ.indicator (fun _ => C)) μ := (integrable_const C).indicator hGood.compl
  change ‖(∫ p, X p ∂μ)-(∫ p, Y p ∂μ)‖ ≤ a+C*μ.real goodᶜ
  rw [← integral_sub hX hY]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hX.sub hY).norm ((integrable_const a).add hBad) hPoint).trans_eq ?_)
  change (∫ p, a+goodᶜ.indicator (fun _ => C) p ∂μ) = a+C*μ.real goodᶜ
  rw [integral_add (integrable_const a) hBad,integral_indicator_const _ hGood.compl,smul_eq_mul]
  simp [mul_comm C]

/-- The actual deformed factorial expectation equals its native array
integral, and the translated GOE side uses only the stated native label
tuples. The good event charges the original finite factorial cardinality. -/
theorem norm_factorialTest_sub_integral_native_shift_band_le_of_good
    {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (UpperEntries n)} [IsFiniteMeasure μ] {X Y : Ω → Fin n → ℝ}
    (hX : HasLaw X (μ.map ascendingGOEEigenvalue) P) (hY : AEMeasurable Y P)
    (E E' ρ : ℝ) {shift : Ω → ℝ} (hShift : AEMeasurable shift P)
    (sites : Finset (Fin n)) {F : (Fin k → ℝ) → ℝ} (hF : Continuous F)
    {B a S : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) (ha : 0 ≤ a) (hSupport : ∀ v i, S < |v i| → F v = 0)
    {good : Set Ω} (hGood : MeasurableSet good) :
    let x (p : Ω) (i : Fin n) := (n:ℝ)*ρ*(X p i-E)
    let y (p : Ω) (i : Fin n) := (n:ℝ)*ρ*(Y p i-E')+shift p
    (∀ᵐ p ∂P.restrict good, (∀ i ∉ sites, S < |y p i|) ∧
      ‖(∑ u : Fin k ↪ Fin n, F (fun i => x p (u i)))-
        (∑ u : Fin k ↪ Fin n, F (fun i => y p (u i)))‖ ≤ a) →
    ‖factorialTest μ E ρ F-
      (∫ p, ∑ u ∈ orderedFactorialBand k sites, F (fun i => y p (u i)) ∂P)‖ ≤
      a+2*(n:ℝ)^k*B*P.real goodᶜ := by
  intro x y hLocal
  have hx : AEMeasurable x P := AEMeasurable.of_eval fun i =>
    (((measurable_pi_apply i).comp_aemeasurable hX.aemeasurable).sub_const _).const_mul _
  have hy : AEMeasurable y P := AEMeasurable.of_eval fun i =>
    ((((measurable_pi_apply i).comp_aemeasurable hY).sub_const _).const_mul _).add hShift
  have h := norm_integral_orderedFactorialSum_sub_band_le_of_ae_good_bound (x:=x) (y:=y)
    P hx hy sites hF hB ha hGood (hLocal.mono fun p hp => by
      change ‖(∑ u : Fin k ↪ Fin n, F (fun i => x p (u i)))-
        (∑ u ∈ orderedFactorialBand k sites, F (fun i => y p (u i)))‖ ≤ a
      rw [← sum_orderedFactorialSum_eq_band_of_outside sites (y p) hSupport hp.1]
      exact hp.2)
  change ‖(∫ p, ∑ u : Fin k ↪ Fin n, F (fun i => (n:ℝ)*ρ*(X p (u i)-E)) ∂P)-
    (∫ p, ∑ u ∈ orderedFactorialBand k sites, F (fun i => y p (u i)) ∂P)‖ ≤ _ at h
  rw [← factorialTest_eq_integral_of_hasLaw_ascending hX E ρ hF.measurable hB] at h
  exact h.trans_eq (by ring)

end LevyProbe
