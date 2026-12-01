module

public import Gaussian.DysonPaddedPairWindow
public import Gaussian.DysonPaddedDilation
public import Gaussian.DysonWindowDilation
public import Gaussian.DysonWindowTranslation
public import Gaussian.DysonJointEndpointAffine

/-! The actual padded interpolation in canonical centered, dimension-normalized coordinates. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : Measure (DysonPaddedBrownianSamples n)} {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

/-- The dimension-normalized observation horizon, equal to the native
time horizon times the energy compression. -/
def normalizedHorizon (n : ℕ) (T : ℝ≥0) : ℝ :=
  dysonPaddedEnergyScale n^2*((dysonPaddedClockRatio n*T:ℝ≥0):ℝ)

theorem normalizedHorizon_eq (n : ℕ) (T : ℝ≥0) :
    normalizedHorizon n T = dysonPaddedEnergyScale n*(T:ℝ) :=
  dysonPadded_dilatedClock n T

theorem normalizedHorizon_nonneg (n : ℕ) (T : ℝ≥0) : 0 ≤ normalizedHorizon n T := by
  unfold normalizedHorizon
  positivity

/-- The normalized initial array; (b) is a fixed scalar energy
translation at the currently chosen interpolation label. -/
def normalizedStart (b : ℝ) (α : Icc (0:ℝ) 1) (p : Ω × DysonPaddedBrownianSamples n) : Fin (2*n+1) → ℝ :=
  dysonPaddedEnergyScale n • dysonPaddedPairStart center outer gap (fun k => d k p.1) α.val+(fun _ => b)

/-- The normalized common additive driving signal. -/
def normalizedSignal (R : DysonPaddedPairWindow P Q T center outer gap d)
    (p : DysonPaddedBrownianSamples n) : DysonWindowPath (2*n+1) (normalizedHorizon n T) :=
  dysonWindowDilation (dysonPaddedEnergyScale n) (dysonPaddedEnergyScale_pos n) (R.signal p)

/-- The normalized actual path at any interpolation label, with arbitrary
fixed energy translation at that label. -/
def normalizedPath (R : DysonPaddedPairWindow P Q T center outer gap d) (b : ℝ) (α : Icc (0:ℝ) 1)
    (p : Ω × DysonPaddedBrownianSamples n) : DysonWindowPath (2*n+1) (normalizedHorizon n T) :=
  dysonWindowTranslation b
    (dysonWindowDilation (dysonPaddedEnergyScale n) (dysonPaddedEnergyScale_pos n) (R.paddedPath α p))

/-- The normalized paths solve the exact Gaussian Dyson graph with the
same common normalized signal at all labels simultaneously. -/
theorem ae_normalized_graph (R : DysonPaddedPairWindow P Q T center outer gap d)
    (b : Icc (0:ℝ) 1 → ℝ) :
    ∀ᵐ p ∂(P.prod Q), ∀ α : Icc (0:ℝ) 1,
      ((normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d) (b α) α p,R.normalizedSignal p.2),
        R.normalizedPath (b α) α p) ∈
      dysonWindowSolutionGraph (2*n+1) (normalizedHorizon_nonneg n T) := by
  filter_upwards [R.padded_graph] with p hp
  intro α
  exact dysonWindowSolutionGraph_translate (normalizedHorizon_nonneg n T) (b α)
    (dysonWindowSolutionGraph_dilate (NNReal.coe_nonneg _) (dysonPaddedEnergyScale_pos n) (hp α))

/-- The actual normalized label family retains the full conditional law
of the Gaussian matrix at its compressed variance time. -/
theorem hasLaw_normalized_endpoint (R : DysonPaddedPairWindow P Q T center outer gap d)
    (b : ℝ) (α : Icc (0:ℝ) 1) (u : Icc (0:ℝ) (normalizedHorizon n T)) :
    let D := normalizedStart (center:=center) (outer:=outer) (gap:=gap) (d:=d) b α
    HasLaw (fun p => (D p,R.normalizedPath b α p u))
      ((((P.prod Q).map D).prod (goe (2*n+1))).map
        (fun p : (Fin (2*n+1) → ℝ) × UpperEntries (2*n+1) =>
          (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt u.val • p.2)))) (P.prod Q) := by
  intro D
  let a := dysonPaddedEnergyScale n
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have hA : 0 < a^2 := by positivity
  let v : Icc (0:ℝ) ((dysonPaddedClockRatio n*T:ℝ≥0):ℝ) :=
    ⟨u.val/a^2,div_nonneg u.property.1 hA.le,
      (div_le_iff₀ hA).2 (by simpa only [normalizedHorizon,mul_comm ((dysonPaddedClockRatio n*T:ℝ≥0):ℝ)]
        using u.property.2)⟩
  have hU : a^2*v.val = u.val := by
    change a^2*(u.val/a^2) = u.val
    field_simp
  have hR := hasLaw_dyson_joint_endpoint_affine (R.padded_law α v) ha.le b
  rw [hU] at hR
  exact hR

end DysonPaddedPairWindow
end LevyProbe
