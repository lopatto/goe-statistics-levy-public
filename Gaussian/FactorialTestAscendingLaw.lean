module

public import Gaussian.LSYEndpointUnfolding
public import Gaussian.FactorialCouplingEmbeddedExpectation

/-! Spectral path observations recover exactly the matrix factorial law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- Recover the original law-based factorial test on any carrier whose
observed ordered spectrum has the correct matrix spectral law. -/
theorem factorialTest_eq_integral_of_hasLaw_ascending {n k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure (UpperEntries n)}
    [IsFiniteMeasure μ] {x : Ω → Fin n → ℝ}
    (hx : HasLaw x (μ.map ascendingGOEEigenvalue) P) (E ρ : ℝ)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) :
    factorialTest μ E ρ F = ∫ ω, ∑ ι : Fin k ↪ Fin n,
      F (fun i => (n:ℝ)*ρ*(x ω (ι i)-E)) ∂P := by
  let test (v : Fin n → ℝ) := ∑ ι : Fin k ↪ Fin n, F (fun i => (n:ℝ)*ρ*(v (ι i)-E))
  have hTest : Measurable test := by
    apply Finset.measurable_sum
    intro ι _
    exact hF.comp (Measurable.of_eval fun i => by fun_prop)
  rw [factorialTest_eq_integral_ascendingLaw μ E ρ hF hB]
  exact (hx.integral_comp hTest.aestronglyMeasurable).symm

/-- A pathwise fixed-energy coupling through a rank embedding transfers
the actual matrix factorials, even when the matrix sizes differ. -/
theorem norm_factorialTest_sub_le_of_embedded_ascending_coupling {n m k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (UpperEntries n)} {ν : Measure (UpperEntries m)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ}
    (hx : HasLaw x (μ.map ascendingGOEEigenvalue) P)
    (hy : HasLaw y (ν.map ascendingGOEEigenvalue) P)
    (E E' ρ ρ' : ℝ) (j : Fin n ↪ Fin m)
    {F : (Fin k → ℝ) → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K F)
    {R e B : ℝ} (he : 0 ≤ e) (hB : ∀ v, ‖F v‖ ≤ B)
    (hSupport : ∀ v i, R < |v i| → F v = 0) (sites : Finset (Fin n))
    {good : Set Ω} (hGood : MeasurableSet good) :
    let a (ω : Ω) (i : Fin n) := (n:ℝ)*ρ*(x ω i-E)
    let b (ω : Ω) (i : Fin m) := (m:ℝ)*ρ'*(y ω i-E')
    (∀ᵐ ω ∂(P.restrict good),
      (∀ i ∉ Set.range j, R < |b ω i|) ∧
      (∀ i ∉ sites, R < |a ω i| ∧ R < |b ω (j i)|) ∧
      ∀ i ∈ sites, |a ω i-b ω (j i)| ≤ e) →
    ‖factorialTest μ E ρ F-factorialTest ν E' ρ' F‖ ≤
      (sites.card : ℝ)^k*((K : ℝ)*e)+((n:ℝ)^k+(m:ℝ)^k)*B*P.real goodᶜ := by
  intro a b hLocal
  rw [factorialTest_eq_integral_of_hasLaw_ascending hx E ρ hLip.continuous.measurable hB,
    factorialTest_eq_integral_of_hasLaw_ascending hy E' ρ' hLip.continuous.measurable hB]
  have ha : AEMeasurable a P := AEMeasurable.of_eval fun i =>
    (((measurable_pi_apply i).comp_aemeasurable hx.aemeasurable).sub_const _).const_mul _
  have hb : AEMeasurable b P := AEMeasurable.of_eval fun i =>
    (((measurable_pi_apply i).comp_aemeasurable hy.aemeasurable).sub_const _).const_mul _
  exact norm_integral_orderedFactorialSum_sub_le_of_embedded_local_coupling P j ha hb hLip he hB
    hSupport sites hGood hLocal

end LevyProbe
