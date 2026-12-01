module

public import Reduction.Contracts

/-! The fixed-energy transfer and its explicit Poisson and index-partition obligations. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

/-- `correlation`: the unfolded factorial test integral. -/
def factorialTest {n m : ℕ} (law : Measure (UpperEntries n)) (E ρ : ℝ)
    (F : (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ a, F (fun i => (n : ℝ) * ρ * (a i - E)) ∂(correlation law m)

/-- `gtestimate`: the corresponding ordinary product, with repeated indices allowed. -/
def ordinaryTest {n m : ℕ} (law : Measure (UpperEntries n)) (E ρ : ℝ)
    (F : (Fin m → ℝ) → ℝ) : ℝ := by
  classical
  exact ∫ x, ∑ js : Fin m → Fin n, F (fun i => (n : ℝ) * ρ * (eigenvalue x (js i) - E)) ∂law

/-- `gtestimate` and the final proof of `alpha12`: the normalized Poisson kernel. -/
def poissonKernel (h x : ℝ) : ℝ := h / (Real.pi * (x ^ 2 + h ^ 2))

/-- `gtestimate`: convolution against the product Poisson kernel in unfolded coordinates. -/
def poissonSmooth {m : ℕ} (h : ℝ) (F : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  ∫ a, F a * ∏ i, poissonKernel h (x i - a i)

/-- `gtestimate`: test integral of the normalized imaginary trace products. -/
def traceTest {n m : ℕ} (law : Measure (UpperEntries n)) (E ρ η : ℝ)
    (F : (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ a, F a * (∫ x, (∏ i, (traceResolvent x (E + a i / ((n : ℝ)*ρ)) η).im) /
    ((Real.pi * ρ)^m) ∂law)

/-- `gtestimate`: the single-matrix spectral and Fubini identity for smoothed products. -/
def PoissonProductIdentity : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ (law : Measure (UpperEntries n)), IsProbabilityMeasure law →
    ∀ E ρ η : ℝ, 0 < ρ → 0 < η →
      ∀ F : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
        ordinaryTest law E ρ (poissonSmooth ((n : ℝ) * ρ * η) F) = traceTest law E ρ η F

/-- `gtestimate`: integrate the uniform trace error over the support of the test.
Only a fixed compact neighborhood of `E` is needed. -/
def IntegratedTraceComparison : Prop :=
  ∀ (H V : MatrixLaws) (lo hi E ρ τ : ℝ) (m : ℕ),
    (∀ n, IsProbabilityMeasure (H n)) → (∀ n, IsProbabilityMeasure (V n)) →
    E ∈ Ioo lo hi → 0 < ρ → 0 < m → 0 < τ → τ < 1 →
    TraceComparison H V (Icc lo hi) m τ →
    ∀ F : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      Tendsto (fun n =>
        traceTest (H n) E ρ (Real.rpow n (-1-τ)) F -
        traceTest (V n) E ρ (Real.rpow n (-1-τ)) F) atTop (𝓝 0)

/-- `estimategijrijtij` and the proof of `alpha12`: removing the smoothing uses
the local-count bounds at heights slightly above the microscopic scale. -/
def RemovePoissonSmoothing : Prop :=
  ∀ (laws : MatrixLaws) (lo hi E ρ τ : ℝ) (m : ℕ),
    (∀ n, IsProbabilityMeasure (laws n)) →
    E ∈ Ioo lo hi → 0 < ρ → 0 < m → 0 < τ → τ < 1 →
    (∀ σ : ℝ, 0 < σ → σ < 1 → NearEntries laws (Icc lo hi) σ) →
    ∀ F : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      Tendsto (fun n => ordinaryTest (laws n) E ρ
        (poissonSmooth ((n : ℝ) * ρ * Real.rpow n (-1-τ)) F) -
        ordinaryTest (laws n) E ρ F) atTop (𝓝 0)

/-- `correlation` and the proof of `alpha12`: the ordered-distinct test has a finite
linear expansion in ordinary tests of the coordinate repetitions. The same coefficients
and tests apply to every dimension and law. -/
def PartitionExpansion : Prop :=
  ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    ∃ L : ℕ, ∃ dimensions : Fin L → ℕ, ∃ weights : Fin L → ℝ,
      ∃ tests : ∀ j, (Fin (dimensions j) → ℝ) → ℝ,
        (∀ j, 0 < dimensions j ∧ dimensions j ≤ k ∧
          ContDiff ℝ ∞ (tests j) ∧ HasCompactSupport (tests j)) ∧
        ∀ (n : ℕ) (law : Measure (UpperEntries n)), IsProbabilityMeasure law →
          ∀ E ρ : ℝ, factorialTest law E ρ F =
            ∑ j, weights j * ordinaryTest law E ρ (tests j)

/-- `gtestimate`: combine the integrated trace comparison with the two smoothing errors. -/
theorem ordinaryTransfer (poisson : PoissonProductIdentity)
    (integrate : IntegratedTraceComparison) (unsmooth : RemovePoissonSmoothing)
    {H V : MatrixLaws} (hH : ∀ n, IsProbabilityMeasure (H n))
    (hV : ∀ n, IsProbabilityMeasure (V n)) {lo hi E ρ : ℝ}
    (hE : E ∈ Ioo lo hi) (hρ : 0 < ρ)
    (nearH : ∀ σ : ℝ, 0 < σ → σ < 1 → NearEntries H (Icc lo hi) σ)
    (nearV : ∀ σ : ℝ, 0 < σ → σ < 1 → NearEntries V (Icc lo hi) σ)
    (trace : ∀ m : ℕ, 0 < m → ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      TraceComparison H V (Icc lo hi) m τ)
    (m : ℕ) (hm : 0 < m) (F : (Fin m → ℝ) → ℝ)
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    Tendsto (fun n => ordinaryTest (H n) E ρ F - ordinaryTest (V n) E ρ F) atTop (𝓝 0) := by
  obtain ⟨τ, hτ, hτ₁, htrace⟩ := trace m hm
  have hI := integrate H V lo hi E ρ τ m hH hV hE hρ hm hτ hτ₁ htrace F hF hFc
  have h₁ := unsmooth H lo hi E ρ τ m hH hE hρ hm hτ hτ₁ nearH F hF hFc
  have h₂ := unsmooth V lo hi E ρ τ m hV hE hρ hm hτ hτ₁ nearV F hF hFc
  have hlim := (hI.sub h₁).add h₂
  simp only [sub_zero, add_zero] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hη : 0 < Real.rpow n (-1-τ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  rw [poisson n m hn hm (H n) (hH n) E ρ _ hρ hη F hF hFc,
    poisson n m hn hm (V n) (hV n) E ρ _ hρ hη F hF hFc]
  ring

/-- `universality2`: ordinary comparison implies ordered factorial comparison
by the common finite partition expansion. -/
theorem factorialTransfer (partitions : PartitionExpansion)
    {H V : MatrixLaws} (hH : ∀ n, IsProbabilityMeasure (H n))
    (hV : ∀ n, IsProbabilityMeasure (V n)) {E ρ : ℝ}
    (ordinary : ∀ m : ℕ, 0 < m → ∀ F : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ F →
      HasCompactSupport F →
        Tendsto (fun n => ordinaryTest (H n) E ρ F - ordinaryTest (V n) E ρ F) atTop (𝓝 0))
    (k : ℕ) (hk : 0 < k) (F : (Fin k → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) :
    Tendsto (fun n => factorialTest (H n) E ρ F - factorialTest (V n) E ρ F) atTop (𝓝 0) := by
  obtain ⟨L, dims, weights, tests, htests, hformula⟩ := partitions k hk F hF hFc
  have hsum : Tendsto
      (fun n => ∑ j, weights j *
        (ordinaryTest (H n) E ρ (tests j) - ordinaryTest (V n) E ρ (tests j))) atTop (𝓝 0) := by
    have h (j : Fin L) := (ordinary (dims j) (htests j).1 (tests j) (htests j).2.2.1
      (htests j).2.2.2).const_mul (weights j)
    simpa using tendsto_finsetSum Finset.univ (fun j _ => h j)
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
  change _ = factorialTest (H n) E ρ F - factorialTest (V n) E ρ F
  rw [hformula n (H n) (hH n) E ρ, hformula n (V n) (hV n) E ρ, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- `universality2`: compose factorial comparison between the two actual models
with the perturbed model's fixed-energy universality. -/
theorem universalityTransfer {H V : MatrixLaws} {E ρ : ℝ}
    (hV : FixedEnergyUniversal V (fun _ => fun _ => ρ) E)
    (comparison : ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F →
      HasCompactSupport F →
        Tendsto (fun n => factorialTest (H n) E ρ F - factorialTest (V n) E ρ F) atTop (𝓝 0)) :
    FixedEnergyUniversal H (fun _ => fun _ => ρ) E := by
  refine ⟨hV.1, fun k hk F hF hFc => ?_⟩
  have hlim := (comparison k hk F hF hFc).add (hV.2 k hk F hF hFc)
  simp only [add_zero] at hlim
  refine hlim.congr' (Filter.Eventually.of_forall fun n => ?_)
  dsimp [factorialTest]
  ring

end LevyProbe
