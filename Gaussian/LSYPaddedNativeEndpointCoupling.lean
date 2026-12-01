module

public import Gaussian.LSYPaddedFixedEnergyCoordinates
public import Gaussian.DysonPaddedTraceTrack

/-! Transfer the actual centered padded trajectory estimate to native microscopic positions. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LevyProbe
namespace DysonPaddedPairWindow

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : Measure (DysonPaddedBrownianSamples n)} {T : ℝ≥0}
  {center : Bool → Fin (n+1)} {outer gap : ℝ} {d : Bool → Ω → Fin (n+1) → ℝ}

/-- At either pure label, the real-time trace track is the exact normalized
path reading at the corresponding physical native observation time. -/
theorem normalizedTraceTrack_zero_endpoint_at_originalTime
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (p : Ω × DysonPaddedBrownianSamples n) (b : Bool) (t : Icc (0:ℝ) (T:ℝ)) :
    R.normalizedTraceTrack (fun _ => 0) p (dysonPaddedEndpointLabel b).val
      (normalizedTime n t).val =
    R.normalizedPath 0 (dysonPaddedEndpointLabel b) p (normalizedTime n t) := by
  let a := dysonPaddedEndpointLabel b
  let s := normalizedTime n t
  change R.normalizedTraceTrack (fun _ => 0) p a.val s.val = R.normalizedPath 0 a p s
  rw [normalizedTraceTrack,dite_eq_left a.property,extendDysonWindowPath_of_mem _ _ s.property]
  simp only [mul_zero,add_zero]

/-- The paired microscopic comparison on the original carrier loses only
the two original position errors, the measured reference-center errors,
and the stated error in replacing the padded parabolic shift by the
actual native primitive difference. -/
theorem abs_native_centered_endpoint_sub_shift_le_of_padded
    (R : DysonPaddedPairWindow P Q T center outer gap d)
    (p : Ω × DysonPaddedBrownianSamples n) (t : Icc (0:ℝ) (T:ℝ))
    (rank : Bool → Fin (n+1)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (energy observed positionError centerError : Bool → ℝ)
    (parabolicShift nativeShift eFlow eShift : ℝ)
    (hAligned : dysonPaddedRank (center true) (rank true) = dysonPaddedRank (center false) (rank false)) :
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let a := dysonPaddedEnergyScale n
    let j := dysonPaddedRank (center true) (rank true)
    let padded (b : Bool) :=
      R.normalizedTraceTrack (fun _ => 0) p (dysonPaddedEndpointLabel b).val (normalizedTime n t).val j
    let native (b : Bool) := R.nativePath b p t (rank b)
    (∀ b, |R.paddedEndpoint b p t (dysonPaddedRank (center b) (rank b))-native b| ≤ positionError b) →
    (∀ b, |observed b-a*energy b| ≤ centerError b) →
    |(padded true-observed true)-(padded false-observed false)-parabolicShift| ≤ eFlow →
    |M*ρ*parabolicShift-nativeShift| ≤ eShift →
    |N*ρ*(native true-energy true)-N*ρ*(native false-energy false)-nativeShift| ≤
      M*ρ*eFlow+eShift+N*ρ*(positionError true+positionError false)+
        M*ρ*(centerError true+centerError false) := by
  intro N M a j padded native hPositions hCenters hFlow hShift
  have hnρ : 0 ≤ N*ρ := mul_nonneg (Nat.cast_nonneg _) hρ
  have hmρ : 0 ≤ M*ρ := mul_nonneg (Nat.cast_nonneg _) hρ
  let x (b : Bool) := N*ρ*(native b-energy b)
  let z (b : Bool) := M*ρ*(padded b-observed b)
  have hRank (b : Bool) : dysonPaddedRank (center b) (rank b) = j := by
    cases b
    · exact hAligned.symm
    · rfl
  have hOne (b : Bool) : |z b-x b| ≤ N*ρ*positionError b+M*ρ*centerError b := by
    have hPhys : M*ρ*(padded b-a*energy b) = N*ρ*(R.paddedEndpoint b p t j-energy b) := by
      unfold padded
      rw [R.normalizedTraceTrack_zero_endpoint_at_originalTime]
      simpa only [add_zero] using R.normalized_fixedEnergy_eq_physical 0 (energy b) ρ b p t j
    have hEq : z b-x b = N*ρ*(R.paddedEndpoint b p t j-native b)+M*ρ*(a*energy b-observed b) := by
      calc
        _ = M*ρ*(padded b-a*energy b)-x b+M*ρ*(a*energy b-observed b) := by unfold z; ring
        _ = _ := by rw [hPhys]; unfold x; ring
    have hp := hPositions b
    rw [hRank b] at hp
    have hc := hCenters b
    rw [abs_sub_comm] at hc
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (N*ρ),abs_mul (M*ρ),abs_of_nonneg hnρ,abs_of_nonneg hmρ]
    exact add_le_add (mul_le_mul_of_nonneg_left hp hnρ) (mul_le_mul_of_nonneg_left hc hmρ)
  have hFlow' : |z true-z false-M*ρ*parabolicShift| ≤ M*ρ*eFlow := by
    have hEq : z true-z false-M*ρ*parabolicShift =
        (M*ρ)*((padded true-observed true)-(padded false-observed false)-parabolicShift) := by unfold z; ring
    rw [hEq,abs_mul,abs_of_nonneg hmρ]
    exact mul_le_mul_of_nonneg_left hFlow hmρ
  change |x true-x false-nativeShift| ≤ _
  have hEq : x true-x false-nativeShift =
      (z true-z false-M*ρ*parabolicShift)+(M*ρ*parabolicShift-nativeShift)-
        (z true-x true)+(z false-x false) := by ring
  rw [hEq]
  calc
    _ ≤ |(z true-z false-M*ρ*parabolicShift)+(M*ρ*parabolicShift-nativeShift)-
        (z true-x true)|+|z false-x false| := abs_add_le _ _
    _ ≤ (|(z true-z false-M*ρ*parabolicShift)+(M*ρ*parabolicShift-nativeShift)|+
        |z true-x true|)+|z false-x false| := by
      apply add_le_add_left
      simpa only [sub_zero,zero_sub,abs_neg] using
        abs_sub_le ((z true-z false-M*ρ*parabolicShift)+(M*ρ*parabolicShift-nativeShift)) 0 (z true-x true)
    _ ≤ (M*ρ*eFlow+eShift+(N*ρ*positionError true+M*ρ*centerError true))+
        (N*ρ*positionError false+M*ρ*centerError false) :=
      add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add hFlow' hShift)) (hOne true)) (hOne false)
    _ = _ := by ring

end DysonPaddedPairWindow
end LevyProbe
