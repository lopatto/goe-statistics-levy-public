module

public import Comparison.ResolventVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differentiating the spectral resolvent along a path of matrices

The entrywise derivative follows from the two-resolvent identity and the
slope characterization of the derivative. The calculation uses positive
spectral height and does not choose or differentiate individual eigenvectors.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace LevyProbe

/-- `psif`: the first variation of a resolvent entry in an upper-entry direction. -/
def resolventEntryVariation {n : ℕ} (x v : UpperEntries n) (i j : Fin n) (E η : ℝ) : ℂ :=
  -∑ l : Fin n, (∑ k : Fin n, resolventEntry x i k E η * ((symmetricFill v k l : ℝ) : ℂ)) *
    resolventEntry x l j E η

/-- `psif`: an arbitrary differentiable path satisfies the resolvent derivative
identity entry by entry. -/
theorem hasDerivAt_resolventEntry_path {n : ℕ} {X : ℝ → UpperEntries n} {v : UpperEntries n}
    {γ : ℝ} (hX : HasDerivAt X v γ) (i j : Fin n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun t => resolventEntry (X t) i j E η) (resolventEntryVariation (X γ) v i j E η) γ := by
  let A (k l : Fin n) (t : ℝ) : ℂ := (symmetricFill (X t) k l : ℝ)
  let G (k l : Fin n) (t : ℝ) := resolventEntry (X t) k l E η
  have hA (k l : Fin n) : HasDerivAt (A k l) ((symmetricFill v k l : ℝ) : ℂ) γ := by
    let a : UpperIndex n := ⟨(min k l, max k l), (min_le_left _ _).trans (le_max_left _ _)⟩
    have hc := (hasDerivAt_pi.1 hX) a
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt γ hc
  have hG (l : Fin n) : Tendsto (G l j) (𝓝[≠] γ) (𝓝 (G l j γ)) :=
    ((continuous_resolventEntry l j E η hη.ne').continuousAt.comp hX.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hSlope (t : ℝ) : slope (G i j) γ t =
      -∑ l : Fin n, (∑ k : Fin n, G i k γ * slope (A k l) γ t) * G l j t := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
      (spectralResolvent_sub (X γ) (X t) E E hη hη)
    have heq : G i j γ - G i j t =
        ∑ l : Fin n, (∑ k : Fin n, G i k γ * (A k l t - A k l γ)) * G l j t := by
      have hshift (k l : Fin n) : shiftedMatrix (X t) E η k l - shiftedMatrix (X γ) E η k l =
          A k l t - A k l γ := by
        simpa only [Matrix.sub_apply, Complex.ofReal_sub, A] using
          shiftedMatrix_sub_apply_same_parameter (X γ) (X t) k l E η
      simpa only [Matrix.sub_apply, Matrix.mul_apply, spectralResolvent, Matrix.of_apply,
        hshift, G] using h
    rw [slope_def_module, ← neg_sub (G i j γ) (G i j t), heq, smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← smul_mul_assoc, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [slope_def_module, Algebra.mul_smul_comm]
  rw [hasDerivAt_iff_tendsto_slope]
  have hl (l : Fin n) : Tendsto (fun t => (∑ k : Fin n, G i k γ * slope (A k l) γ t) * G l j t)
      (𝓝[≠] γ) (𝓝 ((∑ k : Fin n, G i k γ * ((symmetricFill v k l : ℝ) : ℂ)) * G l j γ)) := by
    exact (tendsto_finsetSum Finset.univ fun k _ => tendsto_const_nhds.mul (hA k l).tendsto_slope).mul (hG l)
  have hlim := (tendsto_finsetSum Finset.univ fun l _ => hl l).neg
  exact hlim.congr' (Eventually.of_forall fun t => (hSlope t).symm)

/-- `psif`: the upper-entry derivative of the interpolation, before projecting
to a real or imaginary resolvent coordinate. -/
def interpolateVelocity {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (γ : ℝ) (xw : UpperEntries n × UpperEntries n) : UpperEntries n :=
  fun k => (xw.1 k - removed p xw.1 k) -
    γ * Real.sqrt (gaussianTime p law n) * xw.2 k / Real.sqrt (1-γ^2)

/-- `psif`: the interpolation has an ordinary derivative before its upper endpoint. -/
theorem hasDerivAt_interpolate {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n : ℕ}
    (xw : UpperEntries n × UpperEntries n) {γ : ℝ} (hγ : γ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => interpolate p law t xw) (interpolateVelocity p law γ xw) γ := by
  apply hasDerivAt_pi.2
  intro k
  have hγsq : 0 < 1-γ^2 := by
    have h₁ : 0 < 1-γ := sub_pos.mpr hγ.2
    have h₂ : 0 < 1+γ := by linarith [hγ.1]
    nlinarith [mul_pos h₁ h₂]
  have hSqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1-t^2))
      (-γ / Real.sqrt (1-γ^2)) γ := by
    have hPow : HasDerivAt (fun t : ℝ => 1-t^2) (-(2*γ)) γ := by
      simpa using (hasDerivAt_pow 2 γ).const_sub (1 : ℝ)
    convert hPow.sqrt hγsq.ne' using 1
    rw [show -(2*γ) = (2:ℝ)*(-γ) by ring]
    field_simp
  let a := xw.1 k - removed p xw.1 k
  let w := Real.sqrt (gaussianTime p law n) * xw.2 k
  have hlin : HasDerivAt (fun t : ℝ => removed p xw.1 k + t*a) a γ := by
    simpa using ((hasDerivAt_id γ).mul_const a).const_add (removed p xw.1 k)
  have h := hlin.add (hSqrt.mul_const w)
  convert h using 1
  · funext t
    dsimp [interpolate, a, w]
    ring
  · dsimp [interpolateVelocity, a, w]
    ring

/-- `psif`: the unprojected differentiation formula for an interpolated entry. -/
theorem hasDerivAt_resolventEntry_interpolate {α : ℝ} {n : ℕ} (p : Cutoffs α) (law : EntryLaw α)
    (xw : UpperEntries n × UpperEntries n) (i j : Fin n) (E : ℝ) {η γ : ℝ} (hη : 0 < η)
    (hγ : γ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => resolventEntry (interpolate p law t xw) i j E η)
      (resolventEntryVariation (interpolate p law γ xw) (interpolateVelocity p law γ xw) i j E η) γ :=
  hasDerivAt_resolventEntry_path (hasDerivAt_interpolate p law xw hγ) i j E hη

end LevyProbe
