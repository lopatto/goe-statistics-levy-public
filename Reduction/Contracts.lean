module

public import Reduction.Ensembles
public import Reduction.Eigenvectors
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Explicit local-law, Gaussian, and comparison interfaces for the Section 3 reduction. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

abbrev MatrixLaws := ∀ n, Measure (UpperEntries n)

/-- `definitionde0reta0`: the rectangular spectral domain, always at positive height. -/
def InRectangle (K : Set ℝ) (low high E η : ℝ) : Prop :=
  E ∈ K ∧ 0 < η ∧ low ≤ η ∧ η ≤ high

/-- `mn`: normalized trace of the resolvent. -/
def traceResolvent {n : ℕ} (x : UpperEntries n) (E η : ℝ) : ℂ :=
  (∑ i, diagonalResolvent x i E η) / (n : ℂ)

/-- `c1y`, `mnzs1zomega2`, `rijestimate2`: the common local-law estimates used
on the Section 3 rectangles. Thresholds can depend on the fixed law. -/
def RemovalLocalLaw {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    (K : Set ℝ) (q height rate : ℝ) (diagonalPower : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
    ((removedLaw p law n) {x | ∃ E η, InRectangle K (Real.rpow n (-q)) height E η ∧
      ‖traceResolvent x E η - stieltjes α ((E : ℂ) + Complex.I * (η : ℂ))‖ >
        C * Real.rpow n (-rate)}).toReal ≤ C * Real.exp (-(Real.log n)^2 / C) ∧
    ((removedLaw p law n) {x | ∃ E η i, InRectangle K (Real.rpow n (-q)) height E η ∧
      ‖diagonalResolvent x i E η‖ > C * Real.rpow (Real.log n) (diagonalPower C)}).toReal ≤
        C * Real.exp (-(Real.log n)^2 / C)

/-- `localalpha12`: the bulk local law, with a height chosen independently of the law. -/
def BulkLocal : Prop :=
  ∀ α : ℝ, 1 < α → α < 2 → ∃ height > 0,
    ∀ (p : Cutoffs α) (law : EntryLaw α) (lo hi q : ℝ), lo ≤ hi → 0 ∉ Icc lo hi →
      (2 - α) * p.ν < q → q < p.ν → ∃ rate > 0,
        RemovalLocalLaw p law (Icc lo hi) q height rate (fun _ => 30 / (α - 1))

/-- `alpha02`, `localsmallalpha3`: the exceptional set is locally discrete in the open interval. -/
def ExceptionalSet (A : Set ℝ) : Prop :=
  A ⊆ Ioo 0 2 ∧ A.Countable ∧
    ∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α

/-- `localsmallalpha3`: the usable small-energy local law; its threshold is chosen
before the entry law. The lower height must lie below the Gaussian time scale. -/
def SmallLocal : Prop :=
  ∃ A : Set ℝ, ExceptionalSet A ∧ ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A →
    ∀ p : Cutoffs α, ∃ δ > 0, (2 - α) * p.ν < 1 / 2 - δ ∧ ∃ Cstar > 0,
      ∀ law : EntryLaw α,
        RemovalLocalLaw p law (Icc (-(1 / Cstar)) (1 / Cstar))
          (1 / 2 - δ) (1 / Cstar) (α * δ / 8) id

/-- `bulkpositive` and the discussion before `estimatetij1201`: the positive
boundary value and continuity from above at all points in a fixed interval. -/
def BoundaryRegular (α : ℝ) (K : Set ℝ) : Prop :=
  ∀ E ∈ K, 0 < density α E ∧
    Tendsto (fun z : ℂ => (stieltjes α z).im / Real.pi)
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (density α E))

/-- `eta0rregular`: regularity of a deterministic starting matrix with bound `A`. -/
def RegularAt {n : ℕ} (x : UpperEntries n) (E₀ r low high A : ℝ) : Prop :=
  1 < A ∧ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖ ≤ Real.rpow n A ∧
    ∀ E η, InRectangle (Icc (E₀ - r) (E₀ + r)) low high E η →
      1 / A < (traceResolvent x E η).im ∧ (traceResolvent x E η).im ≤ A

/-- `universalityperturbation2`, `gijtgi`: the finite-empirical scalar subordination equation. -/
def SubordinationAt {n : ℕ} (x : UpperEntries n) (s E η : ℝ) (m : ℂ) : Prop :=
  0 < m.im ∧
    m = traceResolvent x (E + s * m.re) (η + s * m.im)

/-- `universalityperturbation2`: use the unique upper-half-plane subordination value. -/
def freeStieltjes {n : ℕ} (x : UpperEntries n) (s E η : ℝ) : ℂ := by
  classical
  exact if h : ∃! m, SubordinationAt x s E η m then Classical.choose h.exists else 0

/-- `universalityperturbation2`: boundary density of the semicircle convolution. -/
def freeDensity {n : ℕ} (x : UpperEntries n) (s E : ℝ) : ℝ := by
  classical
  exact if h : ∃ d : ℝ, Tendsto (fun η => (freeStieltjes x s E η).im / Real.pi)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 d) then Classical.choose h else 0

/-- `universalityperturbation3`: needed finite-empirical consequence of Biane's boundary theorem. -/
def SubordinationBoundary : Prop :=
  ∀ (n : ℕ) (x : UpperEntries n) (s : ℝ), 0 < n → 0 < s →
    (∀ E η : ℝ, 0 < η → ∃! m, SubordinationAt x s E η m) ∧
      Continuous (freeDensity x s) ∧
      ∀ E, Tendsto (fun η => (freeStieltjes x s E η).im / Real.pi)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (freeDensity x s E))

/-- `gijtgi`: the comparison denominator along the characteristic. -/
def comparisonDenominator {n : ℕ} (x : UpperEntries n) (s E η : ℝ) (i : Fin n) : ℂ :=
  (eigenvalue x i - (E : ℂ) - Complex.I * (η : ℂ) - s * freeStieltjes x s E η)⁻¹

/-- `gijt1`, `gijtgi`: overlaps of a deterministic real unit direction with the initial basis. -/
def comparisonQuadraticForm {n : ℕ} (x : UpperEntries n) (s E η : ℝ)
    (q : Fin n → ℝ) : ℂ :=
  ∑ i, ((∑ j, q j * ((symmetricFill_isHermitian x).eigenvectorBasis i).ofLp j)^2 : ℝ) *
    comparisonDenominator x s E η i

/-- `gijt1`: the needed BHY isotropic law, on its native upper height `1−κr`. -/
def IsotropicGaussianLaw : Prop :=
  ∀ δ κ D A : ℝ, 0 < δ → 0 < κ → κ < 1 → 0 < D → 1 < A →
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      ∀ (x : UpperEntries n) (E₀ r η₀ s : ℝ) (q : Fin n → ℝ),
        (∑ i, q i ^ 2) = 1 → 0 < r → r ≤ 1 → Real.rpow n (δ - 1) ≤ η₀ →
        Real.rpow n (2 * δ) * η₀ < r → RegularAt x E₀ r η₀ 1 A →
        Real.rpow n δ * η₀ ≤ s → s ≤ Real.rpow n (-δ) * r →
        ((gaussianFrom x s) {y | ∃ E η,
          InRectangle (Icc (E₀ - (1-κ)*r) (E₀ + (1-κ)*r))
            (Real.rpow n (4*δ-1)) (1-κ*r) E η ∧
          ‖(∑ i, ∑ j, (q i : ℂ) * resolventEntry y i j E η * q j) -
            comparisonQuadraticForm x s E η q‖ >
              Real.rpow n (2 * δ) / Real.sqrt ((n : ℝ) * η) *
                (comparisonQuadraticForm x s E η q).im}).toReal ≤ C * Real.rpow n (-D)

/-- `gijtgi`: deterministic BHY bounds over the required part of the native window. -/
def DeterministicGaussianLaw : Prop :=
  ∀ δ κ A : ℝ, 0 < δ → 0 < κ → κ < 1 → 1 < A →
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      ∀ (x : UpperEntries n) (E₀ r η₀ s : ℝ),
        0 < r → r ≤ 1 → Real.rpow n (δ - 1) ≤ η₀ →
        Real.rpow n (2 * δ) * η₀ < r → RegularAt x E₀ r η₀ 1 A →
        Real.rpow n δ * η₀ ≤ s → s ≤ Real.rpow n (-δ) * r →
        ∀ E η, InRectangle (Icc (E₀ - (1-κ)*r) (E₀ + (1-κ)*r)) 0 (1-κ*r) E η →
          (n : ℝ)⁻¹ * (∑ i, ‖comparisonDenominator x s E η i‖) ≤ C * Real.log n ∧
          1 / C ≤ (freeStieltjes x s E η).im ∧ (freeStieltjes x s E η).im ≤ C

/-- `universalityperturbation2`: centered LSY comparison for diagonal regular starts
(Theorem 2.2), with eventual positivity of the unfolding from their Lemma A.1. -/
def GaussianFlowAtZero : Prop :=
  ∀ (x : ∀ n, UpperEntries n) (δ A : ℝ) (η₀ r s : ℕ → ℝ),
    0 < δ → δ < 1 → 1 < A →
    (∀ᶠ n in atTop, (∀ i j, i ≠ j → symmetricFill (x n) i j = 0) ∧
      Real.rpow n (δ-1) ≤ η₀ n ∧ η₀ n ≤ Real.rpow n (-δ) ∧
      0 < r n ∧ r n ≤ Real.rpow n (-δ) ∧
      RegularAt (x n) 0 (r n) (η₀ n) 10 A ∧
      Real.rpow n δ * η₀ n ≤ s n ∧ s n ≤ Real.rpow n (-δ) * (r n)^2) →
    (∀ᶠ n in atTop, 0 < freeDensity (x n) (s n) 0) ∧
    ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F →
      HasCompactSupport F →
      Tendsto (fun n =>
        (∫ a, F (fun i => (n : ℝ) * freeDensity (x n) (s n) 0 * a i)
          ∂(correlation (gaussianFrom (x n) (s n)) k)) -
        (∫ a, F (fun i => (n : ℝ) * semicircleDensity 0 * a i) ∂(correlation (goe n) k)))
        atTop (𝓝 0)

/-- `universalityperturbation3`: the GOE compact factorial bound used in the change of scale. -/
def GOECompactBound : Prop :=
  ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F →
    HasCompactSupport F → (∀ x, 0 ≤ F x) → ∃ C : ℝ, ∀ n ≥ k,
      (∫ a, F (fun i => (n : ℝ) * semicircleDensity 0 * a i) ∂(correlation (goe n) k)) ≤ C

/-- `mestimategijestimate`: derived entrywise bound for a deterministic regular start. -/
def GaussianEntryEstimate : Prop :=
  ∀ δ D A high : ℝ, 0 < δ → δ < 1 → 0 < D → 1 < A → 0 < high →
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      ∀ (x : UpperEntries n) (E₀ r η₀ s B : ℝ), 0 < r → r ≤ 1 →
        Real.rpow n (δ-1) ≤ η₀ → Real.rpow n (2*δ) * η₀ < r →
        Real.rpow n δ * η₀ < s → s < Real.rpow n (-δ) * r →
        RegularAt x E₀ r η₀ high A → 1 < B → B < 1/η₀ →
        (∀ E η i, InRectangle (Icc (E₀-r) (E₀+r)) η₀ high E η →
          ‖diagonalResolvent x i E η‖ ≤ B) →
        ((gaussianFrom x s) {y | ∃ E η i j,
          InRectangle (Icc (E₀-r/2) (E₀+r/2)) (Real.rpow n (δ-1)) (high-r/2) E η ∧
          ‖resolventEntry y i j E η‖ > Real.rpow n δ * B}).toReal ≤ C * Real.rpow n (-D)

/-- `t0estimate`: two-sided comparison of the conditional-variance time to its power. -/
def TimeScale : Prop :=
  ∀ (α : ℝ) (p : Cutoffs α) (law : EntryLaw α), 0 < α → α < 2 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
      c * Real.rpow n ((α - 2) * p.ν) ≤ gaussianTime p law n ∧
        gaussianTime p law n ≤ C * Real.rpow n ((α - 2) * p.ν)

/-- `universalityperturbation2`: recentering and diagonalization bridge to general starts. -/
def GeneralGaussianFlow : Prop :=
  ∀ (x : ∀ n, UpperEntries n) (E δ high A : ℝ) (η₀ r s : ℕ → ℝ),
    0 < δ → δ < 1 → 0 < high → 1 < A →
    (∀ᶠ n in atTop, 0 < r n ∧ r n < Real.rpow n (-δ) ∧
      Real.rpow n (δ-1) < η₀ n ∧ η₀ n < Real.rpow n (-2*δ) * (r n)^2 ∧
      RegularAt (x n) E (r n) (η₀ n) high A ∧
      Real.rpow n δ * η₀ n < s n ∧ s n < Real.rpow n (-δ) * (r n)^2) →
    ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F →
      HasCompactSupport F →
      Tendsto (fun n =>
        (∫ a, F (fun i => (n : ℝ) * freeDensity (x n) (s n) E * (a i - E))
          ∂(correlation (gaussianFrom (x n) (s n)) k)) -
        (∫ a, F (fun i => (n : ℝ) * semicircleDensity 0 * a i) ∂(correlation (goe n) k)))
        atTop (𝓝 0)

/-- `decreaseetasum`: simultaneous control off the diagonal for every height above a threshold.
The exponent in the bound can be made arbitrarily small at a fixed lower height. -/
def NearEntries (laws : MatrixLaws) (K : Set ℝ) (σ : ℝ) : Prop :=
  ∀ ε D : ℝ, 0 < ε → 0 < D → ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
    (laws n {x | ∃ E η i j, E ∈ K ∧ 0 < η ∧ Real.rpow n (σ-1) ≤ η ∧
      ‖resolventEntry x i j E η‖ > Real.rpow n ε}).toReal ≤ C * Real.rpow n (-D)

/-- `estimategijrijtij`: one event controls the whole interpolation and spectral window. -/
def NearInterpolation {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    (K : Set ℝ) (σ : ℝ) : Prop :=
  ∀ ε D : ℝ, 0 < ε → 0 < D → ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
    ((jointWithGOE law n) {xw | ∃ E η i j γ, E ∈ K ∧ 0 < η ∧
      Real.rpow n (σ-1) ≤ η ∧ γ ∈ Icc (0 : ℝ) 1 ∧
      ‖resolventEntry (interpolate p law γ xw) i j E η‖ > Real.rpow n ε}).toReal ≤
        C * Real.rpow n (-D)

/-- `gvcompare`: an order-`ℓ` coordinate partial obtained by applying the
Fréchet derivative to unit coordinate vectors. -/
def coordinateDerivative {m ℓ : ℕ} (F : (Fin m → ℝ) → ℝ)
    (j : Fin ℓ → Fin m) (x : Fin m → ℝ) : ℝ :=
  iteratedFDeriv ℝ ℓ F x (fun a => Pi.single (j a) 1)

/-- `gvcompare`: conditional comparison of products and general smooth tests
with the full derivative requirements, an upper bound for the conditional
derivative supremum, and the same exceptional event as in the manuscript. -/
def GreenComparison : Prop :=
  ∀ (α : ℝ) (p : Cutoffs α) (law : EntryLaw α) (m : ℕ), 0 < α → α < 2 → 0 < m →
    ∃ ε rate : ℝ, 0 < ε ∧ 0 < rate ∧ ∀ C₀ > 0, ∃ d₀ : ℕ, ∀ d > d₀,
      ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
        ∀ (energy height : Fin m → ℝ) (F : (Fin m → ℝ) → ℝ)
          (projection : Fin m → Bool) (label : UpperIndex n → Bool),
          (∀ a, Real.rpow n (-2) < height a) → ContDiff ℝ d F →
          (∀ ℓ ≤ d, ∀ j : Fin ℓ → Fin m, ∀ x : Fin m → ℝ,
            (∀ a, |x a| ≤ 2 * Real.rpow n ε) →
              |coordinateDerivative F j x| ≤ Real.rpow n (C₀ * ε)) →
          (∀ ℓ ≤ d, ∀ j : Fin ℓ → Fin m, ∀ x : Fin m → ℝ,
            (∀ a, |x a| ≤ 2 * (n : ℝ)^2) →
              |coordinateDerivative F j x| ≤ Real.rpow n C₀) →
          (let labels := Finset.univ.filter fun ij : Fin n × Fin n =>
             label ⟨(min ij.1 ij.2, max ij.1 ij.2),
               (min_le_left ..).trans (le_max_left ..)⟩
           (labels.card : ℝ) ≤ Real.rpow n (1 + α * p.ρ + ε)) →
          0 < jointWithGOE law n (labelClass p label) →
          let μ := conditionalLabelLaw p law label
          let coords := fun (i j : Fin m → Fin n) (γ : ℝ) xw a =>
            let z := resolventEntry (interpolate p law γ xw) (i a) (j a) (energy a) (height a)
            if projection a then z.im else z.re
          let bad := {xw | ∃ a : Fin m, ∃ i j γ, γ ∈ Icc (0 : ℝ) 1 ∧
            ‖resolventEntry (interpolate p law γ xw) i j (energy a) (height a)‖ >
              Real.rpow n ε}
          ∀ J ≥ 0,
            (∀ ℓ ≤ d, ∀ indices : Fin ℓ → Fin m, ∀ i j : Fin m → Fin n,
              ∀ γ ∈ Icc (0 : ℝ) 1,
                (∫ xw, |coordinateDerivative F indices (coords i j γ xw)| ∂μ) ≤ J) →
            ∀ i j : Fin m → Fin n, ∀ γ ∈ Icc (0 : ℝ) 1,
              |(∫ xw, F (coords i j γ xw) ∂μ) - (∫ xw, F (coords i j 0 xw) ∂μ)| <
                C * Real.rpow n (-rate) * (J+1) + C * (μ bad).toReal * Real.rpow n (C+C₀)

/-- `gtestimate`: quantitative products of the normalized imaginary traces. -/
def TraceComparison (H V : MatrixLaws) (K : Set ℝ) (m : ℕ) (τ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
    ∀ u : Fin m → ℝ, (∀ a, u a ∈ K) →
      let η := Real.rpow n (-1-τ)
      |(∫ x, ∏ a, (traceResolvent x (u a) η).im ∂(H n)) -
        (∫ x, ∏ a, (traceResolvent x (u a) η).im ∂(V n))| ≤ C * Real.rpow n (-c)

end LevyProbe
