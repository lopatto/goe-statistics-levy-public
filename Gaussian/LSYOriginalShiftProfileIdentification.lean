module

public import Gaussian.LSYFourierNativeReferenceLaw
public import Gaussian.LSYNativePaddedShiftClock
public import Gaussian.DysonPaddedDilation

/-! The two characteristic estimates use the same phases as the chosen native comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped BigOperators NNReal

namespace LevyProbe

/-- The native-size clock, jump cutoff, and label cutoff from LSY v4, Appendix C,
agree with the inverse-compressed inputs of both shift laws. -/
theorem lsy_nativePadded_shiftProfile_coordinates
    (n : ℕ) {ρ : ℝ≥0} (hρ : 0 < ρ) (ω₁ ωℓ α : ℝ) :
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let M' := ((2*(n+1)-1:ℕ):ℝ)
    let κ := dysonPaddedEnergyScale n
    let t₁ := M^(ω₁-1)
    (t₁/κ).toNNReal = (M'^(ω₁-1)/(N/M')).toNNReal ∧
    ((M^ωℓ*(M*(ρ:ℝ))⁻¹)/κ).toNNReal =
      (M'^ωℓ/(N*(ρ:ℝ))).toNNReal ∧
    t₁*M^α/κ = M'^(ω₁+α-1)/(N/M') := by
  intro N M M' κ t₁
  have hM' : M' = M := by congr 1
  have hκ : κ = N/M := rfl
  have hN : 0 < N := by dsimp only [N]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hρ' : 0 < (ρ:ℝ) := hρ
  rw [hM',hκ]
  refine ⟨rfl,congrArg Real.toNNReal ?_,?_⟩
  · field_simp [hN.ne',hM.ne',hρ'.ne']
  · dsimp only [t₁]
    rw [← Real.rpow_add hM,show ω₁-1+α = ω₁+α-1 by ring]

/-- The scalar phase in the observed factorial comparison equals the
native spectral statistic of LSY v4 with its deterministic compensation. -/
theorem sum_lsyShift_classicalCompensated_eq_statistic
    {n : ℕ} (f : ℝ → ℝ) (a : Fin n → ℝ) (x : UpperEntries n) :
    (∑ j, (f (ascendingGOEEigenvalue x j)-f (a j))) =
      shiftSpectralStatistic f x-(∑ j, f (a j)) := by
  rw [shiftSpectralStatistic_eq_sum_ascending,Finset.sum_sub_distrib]

end LevyProbe
