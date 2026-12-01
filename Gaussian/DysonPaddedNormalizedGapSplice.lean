module

public import Gaussian.DysonPaddedNormalizedWindow
public import Gaussian.DysonPaddedGapSplice

/-! Microscopic gap coordinates agree between padded normalized time and the physical clock. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

/-- Convert any original physical observation time to the normalized clock. -/
def normalizedTime (n : ℕ) {T : ℝ≥0} (t : Icc (0:ℝ) (T:ℝ)) :
    Icc (0:ℝ) (normalizedHorizon n T) :=
  ⟨dysonPaddedEnergyScale n*t.val,
    mul_nonneg (dysonPaddedEnergyScale_pos n).le t.property.1,
    (mul_le_mul_of_nonneg_left t.property.2 (dysonPaddedEnergyScale_pos n).le).trans_eq
      (normalizedHorizon_eq n T).symm⟩

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : Measure (DysonPaddedBrownianSamples n)} {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

/-- Reading the normalized path at the converted time performs only
the stated affine energy map on the physical padded ranks. -/
theorem normalizedPath_apply_originalTime (R : DysonPaddedPairWindow P Q T center outer gap d)
    (b : ℝ) (α : Icc (0:ℝ) 1) (p : Ω × DysonPaddedBrownianSamples n)
    (t : Icc (0:ℝ) (T:ℝ)) (i : Fin (2*n+1)) :
    R.normalizedPath b α p (normalizedTime n t) i =
      dysonPaddedEnergyScale n *
        dysonPaddedWindowObserve (id : Fin (2*n+1) → Fin (2*n+1)) (R.paddedPath α p) t i+b := by
  let a := dysonPaddedEnergyScale n
  let ha := dysonPaddedEnergyScale_pos n
  let c := dysonPaddedClockRatio n
  let u : Icc (0:ℝ) (a^2*((c*T:ℝ≥0):ℝ)) := normalizedTime n t
  let X := R.paddedPath α p
  have hA : 0 < a^2 := by positivity
  let v : Icc (0:ℝ) ((c*T:ℝ≥0):ℝ) :=
    ⟨u.val/a^2,div_nonneg u.property.1 hA.le,(div_le_iff₀ hA).2 (by
      simpa only [mul_comm ((c*T:ℝ≥0):ℝ)] using u.property.2)⟩
  let w : Icc (0:ℝ) ((c*T:ℝ≥0):ℝ) := dysonWindowClockMap (c:ℝ) (NNReal.coe_nonneg c) t
  have hV : v = w := by
    apply Subtype.ext
    change (a*t.val)/a^2 = (c:ℝ)*t.val
    apply (div_eq_iff (ne_of_gt hA)).2
    have hRecip := dysonPaddedEnergyScale_mul_clock n
    change a*(c:ℝ)=1 at hRecip
    calc
      _ = (a*(c:ℝ))*(a*t.val) := by rw [hRecip,one_mul]
      _ = _ := by ring
  have hEval : dysonWindowDilation a ha X u i = a*X v i :=
    dysonWindowDilation_apply a ha X u i
  change dysonWindowDilation a ha X u i+b = a*X w i+b
  rw [hEval,hV]

/-- After unfolding by the enlarged dimension (2N-1), the normalized
padded gap is the same as unfolding the physical padded gap by (N).
The choice of energy center disappears identically. -/
theorem normalized_gapVector_eq_physical (R : DysonPaddedPairWindow P Q T center outer gap d)
    (shift : ℝ) (b : Bool) (p : Ω × DysonPaddedBrownianSamples n)
    (t : Icc (0:ℝ) (T:ℝ)) {ι : Type*} (c : Fin (2*n+1))
    (rank : ι → Fin (2*n+1)) (ρ : ℝ) :
    dysonRankGapVector (R.normalizedPath shift (dysonPaddedEndpointLabel b) p (normalizedTime n t)) c rank
        ((((2*n+1:ℕ):ℝ))*ρ) =
      dysonRankGapVector (R.paddedEndpoint b p t) c rank ((((n+1:ℕ):ℝ))*ρ) := by
  funext i
  unfold dysonRankGapVector
  rw [R.normalizedPath_apply_originalTime,R.normalizedPath_apply_originalTime,add_sub_add_right_eq_sub]
  exact dysonPadded_dilatedGap n ρ _ _

end DysonPaddedPairWindow
end LevyProbe
