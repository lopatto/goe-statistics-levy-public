module

public import Gaussian.DysonLogMatrixExpansion
public import Gaussian.DysonLogCentering

/-! The actual real matrix Brownian log increment, with its centered second-order terms. -/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- A local increment of the real matrix Brownian log-Vandermonde consists of the diagonal
linear noise and two centered quadratic terms, with no deterministic first-order drift. -/
theorem matrixBrownianDysonLogIncrement_localExpansion {n : ℕ} {K : Set (UpperEntries n)}
    (hK : IsCompact K) (hSimple : ∀ x ∈ K, StrictMono (ascendingGOEEigenvalue x))
    {F : UpperEntries n → Matrix.orthogonalGroup (Fin n) ℝ}
    (hFrame : ∀ x, orthogonalConjugation (F x) (diagonalEntries (ascendingGOEEigenvalue x)) = x)
    {g : ℝ}
    (hGap : ∀ x ∈ K, ∀ i j, i ≠ j → g ≤
      |ascendingGOEEigenvalue x i - ascendingGOEEigenvalue x j|)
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
      |dysonLogVandermonde (ascendingGOEEigenvalue y) - dysonLogVandermonde d -
          ((∑ i, (∑ j ∈ Finset.univ.erase i, (d i - d j)⁻¹) *
            (W i i + matrixBrownianDysonQuadraticIncrement B H₀ t₀ s F g i ω)) -
          (4 : ℝ)⁻¹ * (∑ i, ∑ j ∈ Finset.univ.erase i,
            ((d i - d j)⁻¹)^2 * ((W i i - W j j)^2 - 4*(s : ℝ)/(n : ℝ))))| ≤
        ε * ‖inc‖^2 := by
  obtain ⟨δ, hδ, hExpansion⟩ := dysonLogVandermonde_matrix_localExpansion hK hSimple hε
  refine ⟨δ, hδ, ?_⟩
  intro Ω B H₀ t₀ s ω x y inc d W hx hInc
  have hAdd : x + inc = y := by
    funext q
    change x q + inc q = y q
    simp only [x, y, inc, realUpperEntries, Matrix.sub_apply, Complex.sub_re]
    ring
  have hQ (i : Fin n) : matrixBrownianDysonQuadraticIncrement B H₀ t₀ s F g i ω =
      (∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j)) -
        (s : ℝ) * dysonRepulsion d i :=
    matrixBrownianDysonQuadraticIncrement_eq B H₀ t₀ s F g i ω
      (fun j hj => hGap x hx i j hj.symm)
  have hCenter := dysonLog_centeredTerms_eq (hSimple x hx).injective (fun i => W i i)
    (fun i => ∑ j ∈ Finset.univ.erase i, (W i j)^2 / (d i - d j)) (s : ℝ)
  simp_rw [hQ]
  rw [hCenter]
  have hEstimate := hExpansion x hx (F x) (hFrame x) inc hInc
  dsimp only at hEstimate
  rw [hAdd] at hEstimate
  convert hEstimate using 2 <;> ring

end LevyProbe
