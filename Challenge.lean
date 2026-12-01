module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Delocalization and fixed-energy GOE statistics of Lévy matrices

The theorem bodies are left as `sorry`; the proofs are in `Solution`.
All variables at any fixed matrix size are modelled on the product of the upper-triangular
coordinate spaces, with symmetry imposed by filling the lower triangle.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

/-- `betasigmaalphalaw`, `stable`: the scale with unit two-sided tail constant. -/
def stableScale (α : ℝ) : ℝ :=
  Real.rpow (Real.pi / (2 * Real.sin (Real.pi * α / 2) * Real.Gamma α)) (1 / α)

/-- `betasigmaalphalaw`: the characteristic function of the symmetric stable law. -/
def IsStableLaw (α σ : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ t : ℝ, (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂μ) =
      (Real.exp (-(Real.rpow σ α) * Real.rpow |t| α) : ℂ)

/-- `momentassumption`, `probabilityxij`: the joint law of the allowed pair `(Z,J)`. -/
structure EntryLaw (α : ℝ) where
  joint : Measure (ℝ × ℝ)
  probability : IsProbabilityMeasure joint
  stable : IsStableLaw α (stableScale α) (Measure.map Prod.fst joint)
  symmetricJ : Measure.map (fun x => -x.2) joint = Measure.map Prod.snd joint
  secondMoment : Integrable (fun x => x.2 ^ 2) joint
  symmetricSum : Measure.map (fun x => -(x.1 + x.2)) joint =
    Measure.map (fun x => x.1 + x.2) joint
  tails : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t : ℝ, 0 ≤ t →
    c₁ / Real.rpow (|t| + 1) α ≤ (joint {x | |x.1 + x.2| ≥ t}).toReal ∧
    (joint {x | |x.1 + x.2| ≥ t}).toReal ≤ c₂ / Real.rpow (|t| + 1) α

/-- `momentassumption`: independent coordinates are indexed by the upper triangle. -/
abbrev UpperIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}

/-- `momentassumption`: the upper triangle of the real symmetric matrix. -/
abbrev UpperEntries (n : ℕ) := UpperIndex n → ℝ

/-- `momentassumption`: extend the upper triangle by reflection. -/
def symmetricFill {n : ℕ} (x : UpperEntries n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => x ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩

/-- `momentassumption`: the matrix obtained by reflection is real symmetric. -/
theorem symmetricFill_isHermitian {n : ℕ} (x : UpperEntries n) :
    (symmetricFill x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [symmetricFill, min_comm, max_comm]

/-- `momentassumption`: the common law of a scaled upper-triangular entry. -/
def scaledEntryLaw {α : ℝ} (law : EntryLaw α) (n : ℕ) : Measure ℝ :=
  Measure.map (fun x => Real.rpow n (-1 / α) * (x.1 + x.2)) law.joint

/-- `momentassumption`: the laws of all sizes, each with independent upper-triangular entries. -/
def levySequence {α : ℝ} (law : EntryLaw α) (n : ℕ) : Measure (UpperEntries n) :=
  Measure.pi fun _ : UpperIndex n => scaledEntryLaw law n

/-- `psi`: the closed sector of opening angle `π p`. -/
def sector (p : ℝ) (w : ℂ) : Prop :=
  ∃ r θ : ℝ, 0 ≤ r ∧ |θ| ≤ Real.pi * p / 2 ∧
    w = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

/-- `psi`: the common exponential factor in both Laplace integrals, with `p = α/2`. -/
def laplaceIntegrand (p : ℝ) (z w : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * z) *
    Complex.exp (-(Real.Gamma (1 - p) * Real.rpow t p : ℝ) * w)

/-- `psi`: the fractional inverse-moment integral. -/
def phi (α : ℝ) (z w : ℂ) : ℂ :=
  let p := α / 2
  (∫ t in Ioi (0 : ℝ), (Real.rpow t (p - 1) : ℂ) * laplaceIntegrand p z w t) /
    (Real.Gamma p : ℂ)

/-- `psi`: the first inverse-moment integral. -/
def psi (α : ℝ) (z w : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), laplaceIntegrand (α / 2) z w t

/-- `psi`: the unique sector fixed point, with a totalization outside its domain of uniqueness. -/
def fixedPoint (α : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃! w, sector (α / 2) w ∧ phi α z w = w then Classical.choose h.exists else 0

/-- `stieltjespsi`: the limiting Stieltjes transform for `0 < α < 2` in the upper half-plane. -/
def stieltjes (α : ℝ) (z : ℂ) : ℂ :=
  Complex.I * psi α z (fixedPoint α z)

/-- `stieltjespsi` and the following display: the density from the upper boundary value.
The zero branch totalizes the definition at parameters without a finite boundary value. -/
def density (α E : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, Tendsto
      (fun η : ℝ => (stieltjes α ((E : ℂ) + Complex.I * (η : ℂ))).im / Real.pi)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 r)
    then Classical.choose h else 0

/-- `rhodefinition`: the semicircle density. -/
def semicircleDensity (E : ℝ) : ℝ :=
  Real.sqrt (max (4 - E ^ 2) 0) / (2 * Real.pi)

/-- `gapscorrelations`: GOE upper entries, with diagonal variance twice the off-diagonal variance. -/
def goe (n : ℕ) : Measure (UpperEntries n) :=
  Measure.pi fun ij : UpperIndex n =>
    ProbabilityTheory.gaussianReal 0
      (⟨(if ij.1.1 = ij.1.2 then 2 else 1) / (n : ℝ), by positivity⟩ : NNReal)

/-- `correlation`: real eigenvalues counted with multiplicity. -/
def eigenvalue {n : ℕ} (x : UpperEntries n) (i : Fin n) : ℝ :=
  (symmetricFill_isHermitian x).eigenvalues i

/-- `correlation`: pushforward and sum over all ordered tuples of distinct indices. -/
def correlation {n : ℕ} (μ : Measure (UpperEntries n)) (k : ℕ) : Measure (Fin k → ℝ) := by
  classical
  exact ∑ ι : Fin k ↪ Fin n, Measure.map (fun x i => eigenvalue x (ι i)) μ

/-- `gapscorrelations`, `universality2`: fixed-energy convergence of factorial test integrals. -/
def FixedEnergyUniversal (laws : ∀ n, Measure (UpperEntries n))
    (ρ : ℕ → ℝ → ℝ) (E : ℝ) : Prop :=
  (∀ n : ℕ, 0 < n → 0 < ρ n E) ∧
    ∀ k : ℕ, 0 < k → ∀ F : (Fin k → ℝ) → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      Tendsto (fun n : ℕ =>
        (∫ a, F (fun i => (n : ℝ) * ρ n E * (a i - E)) ∂(correlation (laws n) k)) -
        (∫ a, F (fun i => (n : ℝ) * semicircleDensity 0 * a i) ∂(correlation (goe n) k)))
        atTop (𝓝 0)

/-- `eigenvectors12`, `eigenvectors02`: a unit eigenvector in the window violates the coordinate bound. -/
def delocalizationFailure {n : ℕ} (K : Set ℝ) (δ : ℝ) : Set (UpperEntries n) :=
  {x | ∃ (eigen : ℝ) (u : Fin n → ℝ), eigen ∈ K ∧ (symmetricFill x).mulVec u = eigen • u ∧
    (∑ j, u j ^ 2) = 1 ∧ ∃ j, Real.rpow n (δ - 1 / 2) < |u j|}

/-- `eigenvectors12`, `eigenvectors02`: the tail constant is uniform in all positive sizes. -/
def Delocalized (laws : ∀ n, Measure (UpperEntries n)) (K : Set ℝ) : Prop :=
  ∀ δ D : ℝ, 0 < δ → 0 < D → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 0 < n → (laws n (delocalizationFailure K δ)).toReal < C * Real.rpow n (-D)

/-- `alpha12`: complete delocalization and fixed-energy GOE universality away from zero. -/
theorem alpha12 {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (law : EntryLaw α)
    (lo hi : ℝ) (hK : lo ≤ hi) (h0 : 0 ∉ Icc lo hi) :
    Delocalized (levySequence law) (Icc lo hi) ∧
      ∀ E ∈ Icc lo hi, FixedEnergyUniversal (levySequence law) (fun _ => density α) E := by
  sorry

/-- `alpha02`: both conclusions in a window depending only on the nonexceptional exponent. -/
theorem alpha02 :
    ∃ A : Set ℝ, A ⊆ Ioo 0 2 ∧ A.Countable ∧
      (∀ α ∈ Ioo (0 : ℝ) 2, ∃ r > 0, ∀ β ∈ A, |β - α| < r → β = α) ∧
      ∀ α ∈ Ioo (0 : ℝ) 2, α ∉ A → ∃ c > 0, ∀ law : EntryLaw α,
        Delocalized (levySequence law) (Icc (-c) c) ∧
          ∀ E ∈ Icc (-c) c, FixedEnergyUniversal (levySequence law) (fun _ => density α) E := by
  sorry

end LevyProbe
