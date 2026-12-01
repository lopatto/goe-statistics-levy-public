module

public import Gaussian.DysonQuadraticCompensator
public import Gaussian.GOEEigenvalueUniform

/-! The real Dyson coefficients in the local finite-grid matrix Brownian eigenvalue expansion. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace LevyProbe

/-- Real upper coordinates at the endpoint of the matrix past. -/
def matrixBrownianPastUpper {n : ℕ} {t : ℝ≥0} (p : MatrixBrownianPast n t) : UpperEntries n :=
  realUpperEntries (p ⟨t, le_rfl⟩)

theorem measurable_matrixBrownianPastUpper {n : ℕ} {t : ℝ≥0} :
    Measurable (matrixBrownianPastUpper (n := n) (t := t)) :=
  (measurable_realUpperEntries n).comp (measurable_pi_apply (⟨t, le_rfl⟩ : Iic t))

/-- The quadratic Dyson fluctuation in the ordered frame selected from the left endpoint. -/
def matrixBrownianDysonQuadraticIncrement {n : ℕ} {Ω : Type*} (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ)
    (H₀ : Matrix (Fin n) (Fin n) ℂ) (t₀ s : ℝ≥0)
    (F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ) (g : ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  let U (p : MatrixBrownianPast n t₀) := (F (matrixBrownianPastUpper p))⁻¹
  let c (p : MatrixBrownianPast n t₀) :=
    clippedDysonRowWeights g (ascendingGOEEigenvalue (matrixBrownianPastUpper p)) i
  matrixBrownianWeightedSquareIncrement B H₀ t₀ s U c ω

/-- The actual centered quadratic Dyson grid fluctuation vanishes in mean square as the
deterministic mesh shrinks over a bounded time interval, with fixed positive gap cutoff. -/
theorem integral_sq_matrixBrownianDysonQuadraticIncrement_grid_le {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω]
    {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) (δ : ℝ≥0)
    (hMesh : ∀ j < m, t (j+1) - t j ≤ δ)
    {F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ} (hF : Measurable F)
    {g : ℝ} (hg : 0 < g) (i : Fin n) :
    (∫ ω, (∑ j ∈ Finset.range m,
      matrixBrownianDysonQuadraticIncrement B H₀ (t j) (t (j+1)-t j) F g i ω)^2 ∂P) ≤
      (∑ q : UpperIndex n, 2 * (g⁻¹)^2 * (upperGOEVariance 1 q : ℝ)^2) *
        (δ : ℝ) * ((t m : ℝ) - (t 0 : ℝ)) := by
  let U (j : ℕ) (p : MatrixBrownianPast n (t j)) := (F (matrixBrownianPastUpper p))⁻¹
  let c (j : ℕ) (p : MatrixBrownianPast n (t j)) :=
    clippedDysonRowWeights g (ascendingGOEEigenvalue (matrixBrownianPastUpper p)) i
  have hInv : Measurable (fun W : Matrix.orthogonalGroup (Fin n) ℝ => W⁻¹) :=
    continuous_inv.measurable
  have hU (j : ℕ) : Measurable (U j) :=
    hInv.comp (hF.comp (measurable_matrixBrownianPastUpper (n := n) (t := t j)))
  have hc (j : ℕ) : Measurable (c j) :=
    measurable_clippedDysonRowWeights ((continuous_ascendingGOEEigenvalues n).measurable.comp
      measurable_matrixBrownianPastUpper) g i
  have hBound (j : ℕ) (_hj : j < m) (p : MatrixBrownianPast n (t j)) (q : UpperIndex n) :
      |c j p q| ≤ g⁻¹ := abs_clippedDysonRowWeights_le hg _ i q
  change (∫ ω, (∑ j ∈ Finset.range m, matrixBrownianWeightedSquareIncrement B H₀
    (t j) (t (j+1)-t j) (U j) (c j) ω)^2 ∂P) ≤ _
  exact integral_sq_matrixBrownianWeightedSquareIncrement_grid_le
    hB hInd H₀ t ht m δ hMesh (C := g⁻¹) (inv_nonneg.mpr hg.le)
    (U := U) (c := c) hU hc hBound

/-- Exact algebra for the clipped quadratic term at any single step whose left endpoint has the
required spectral gaps in row i. -/
theorem matrixBrownianDysonQuadraticIncrement_eq {n : ℕ} {Ω : Type*}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0) (F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ)
    (g : ℝ) (i : Fin n) (ω : Ω) :
    let x := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
    let d := ascendingGOEEigenvalue x
    let inc := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
    let W := symmetricFill ((orthogonalConjugation (F x)).symm inc)
    (∀ j ≠ i, g ≤ |d i - d j|) →
    matrixBrownianDysonQuadraticIncrement B H₀ t₀ s F g i ω =
      (∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j)) -
        (s : ℝ) * dysonRepulsion d i := by
  intro x d inc W hGap
  unfold matrixBrownianDysonQuadraticIncrement matrixBrownianWeightedSquareIncrement
  change weightedCenteredSquare (upperGOEVariance s) (clippedDysonRowWeights g d i)
    (orthogonalConjugation (F x)⁻¹ inc) = _
  rw [orthogonalConjugation_inv_apply]
  exact weightedCenteredSquare_clippedDysonRowWeights d i _ s hGap

/-- On a compact simple-spectrum region, the actual one-step eigenvalue change is the diagonal
noise, the real Dyson drift times the step, and the centered quadratic error, with a uniform
little-oh of the squared matrix increment as the remaining error. -/
theorem matrixBrownianDysonIncrement_localExpansion {n : ℕ} {K : Set (UpperEntries n)}
    (hK : IsCompact K) (hSimple : ∀ x ∈ K, StrictMono (ascendingGOEEigenvalue x))
    {F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ}
    (hFrame : ∀ x, orthogonalConjugation (F x) (diagonalEntries (ascendingGOEEigenvalue x)) = x)
    {g : ℝ} (i : Fin n)
    (hGap : ∀ x ∈ K, ∀ j ≠ i, g ≤ |ascendingGOEEigenvalue x i - ascendingGOEEigenvalue x j|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Ω : Type*} (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ)
      (H₀ : Matrix (Fin n) (Fin n) ℂ) (t₀ s : ℝ≥0) (ω : Ω),
      let x := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
      let y := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω)
      let inc := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
        TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
      let d := ascendingGOEEigenvalue x
      let W := symmetricFill ((orthogonalConjugation (F x)).symm inc)
      x ∈ K → ‖inc‖ < δ →
      |ascendingGOEEigenvalue y i - d i - W i i - (s : ℝ) * dysonRepulsion d i -
        matrixBrownianDysonQuadraticIncrement B H₀ t₀ s F g i ω| ≤ ε * ‖inc‖^2 := by
  obtain ⟨δ, hδ, hExpansion⟩ := ascendingGOEEigenvalue_perturbation_uniform_on_simple hK hSimple i hε
  refine ⟨δ, hδ, ?_⟩
  intro Ω B H₀ t₀ s ω x y inc d W hx hInc
  have hAdd : x + inc = y := by
    funext q
    change x q + inc q = y q
    simp only [x, y, inc, realUpperEntries, Matrix.sub_apply, Complex.sub_re]
    ring
  have hQ :
      matrixBrownianDysonQuadraticIncrement B H₀ t₀ s F g i ω =
        (∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j)) -
          (s : ℝ) * dysonRepulsion d i :=
    matrixBrownianDysonQuadraticIncrement_eq B H₀ t₀ s F g i ω (hGap x hx)
  have hEstimate :
      |ascendingGOEEigenvalue (x+inc) i - d i - W i i -
        (∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j))| ≤ ε * ‖inc‖^2 :=
    hExpansion x hx (F x) (hFrame x) inc hInc
  rw [hAdd] at hEstimate
  rw [hQ]
  convert hEstimate using 2
  ring

end LevyProbe
