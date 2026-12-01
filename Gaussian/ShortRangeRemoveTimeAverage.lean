module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Removing a time average using a conservative short-range kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- `universalityperturbation2`: an average with a conservative nonnegative
kernel that is constant in the averaging time inherits the error bounds in
LSY v4 (3.183)–(3.195). The envelope multiplies the near-site time averages,
while the row mass controls both the reference error and far-site contribution. -/
theorem abs_constant_stochastic_average_sub_le {ι : Type*} [DecidableEq ι]
    (sites nearby : Finset ι) (hSubset : nearby ⊆ sites)
    (p q c : ℝ → ι → ℝ) (envelope : ι → ℝ)
    {a b total ref ε δ τ M M' L : ℝ} (hab : a < b)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hRow : ∀ u ∈ Icc a b, (∑ j ∈ sites, p u j) = 1)
    (hNonneg : ∀ u ∈ Icc a b, ∀ j ∈ sites, 0 ≤ p u j)
    (hTotal : ∀ u ∈ Icc a b, (∑ j ∈ sites, p u j*q u j) = total)
    (hEnvelope : ∀ u ∈ Icc a b, ∀ j ∈ nearby, p u j ≤ envelope j)
    (hEnvelopeMass : (∑ j ∈ nearby, envelope j) ≤ L)
    (hFarMass : ∀ u ∈ Icc a b, (∑ j ∈ sites \ nearby, p u j) ≤ τ)
    (hInt : ∀ j ∈ nearby, IntervalIntegrable (fun u => |q u j-c u j|) volume a b)
    (hAverage : ∀ j ∈ nearby, (∫ u in a..b, |q u j-c u j|)/(b-a) ≤ ε)
    (hNearRef : ∀ u ∈ Icc a b, ∀ j ∈ nearby, |c u j-ref| ≤ δ)
    (hFarValue : ∀ u ∈ Icc a b, ∀ j ∈ sites \ nearby, |q u j| ≤ M)
    (hRef : |ref| ≤ M') :
    |total-ref| ≤ L*ε+δ+τ*(M+M') := by
  let nearError (u : ℝ) := ∑ j ∈ nearby, envelope j*|q u j-c u j|
  let K := δ+τ*(M+M')
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hLength : 0 < b-a := sub_pos.mpr hab
  have hEnvelopeNonneg (j : ι) (hj : j ∈ nearby) : 0 ≤ envelope j :=
    (hNonneg a ha j (hSubset hj)).trans (hEnvelope a ha j hj)
  have hPoint (u : ℝ) (hu : u ∈ Icc a b) : |total-ref| ≤ nearError u+K := by
    have hIdentity : total-ref = ∑ j ∈ sites, p u j*(q u j-ref) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hTotal u hu, hRow u hu, one_mul]
    have hAbs : |total-ref| ≤ ∑ j ∈ sites, p u j*|q u j-ref| := by
      rw [hIdentity]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j hj
      rw [abs_mul, abs_of_nonneg (hNonneg u hu j hj)]
    have hNearMass : (∑ j ∈ nearby, p u j) ≤ 1 := by
      have hFarNonneg : 0 ≤ ∑ j ∈ sites \ nearby, p u j :=
        Finset.sum_nonneg fun j hj => hNonneg u hu j (Finset.mem_sdiff.mp hj).1
      calc
        _ ≤ (∑ j ∈ sites \ nearby, p u j)+(∑ j ∈ nearby, p u j) := le_add_of_nonneg_left hFarNonneg
        _ = _ := (Finset.sum_sdiff hSubset).trans (hRow u hu)
    have hNear : (∑ j ∈ nearby, p u j*|q u j-ref|) ≤ nearError u+δ := by
      calc
        _ ≤ ∑ j ∈ nearby, (envelope j*|q u j-c u j|+δ*p u j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hP := hNonneg u hu j (hSubset hj)
          have hSub : |q u j-ref| ≤ |q u j-c u j|+|c u j-ref| := by
            rw [show q u j-ref = (q u j-c u j)+(c u j-ref) by ring]
            exact abs_add_le _ _
          calc
            _ ≤ p u j*(|q u j-c u j|+|c u j-ref|) := mul_le_mul_of_nonneg_left hSub hP
            _ = p u j*|q u j-c u j|+|c u j-ref| * p u j := by ring
            _ ≤ _ := add_le_add
              (mul_le_mul_of_nonneg_right (hEnvelope u hu j hj) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (hNearRef u hu j hj) hP)
        _ = nearError u+δ*(∑ j ∈ nearby, p u j) := by
          simp only [nearError, Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := add_le_add_right (mul_le_of_le_one_right hδ hNearMass) _
    have hFar : (∑ j ∈ sites \ nearby, p u j*|q u j-ref|) ≤ τ*(M+M') := by
      calc
        _ ≤ ∑ j ∈ sites \ nearby, p u j*(M+M') := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hFarValue u hu j hj) hRef))
            (hNonneg u hu j (Finset.mem_sdiff.mp hj).1)
        _ = (∑ j ∈ sites \ nearby, p u j)*(M+M') := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hFarMass u hu) (add_nonneg hM hM')
    rw [← Finset.sum_sdiff hSubset] at hAbs
    exact (hAbs.trans (add_le_add hFar hNear)).trans_eq (by dsimp only [K]; ring)
  have hWeightedInt (j : ι) (hj : j ∈ nearby) :
      IntervalIntegrable (fun u => envelope j*|q u j-c u j|) volume a b :=
    (hInt j hj).const_mul _
  have hNearInt : IntervalIntegrable nearError volume a b := by
    have hEq : nearError = ∑ j ∈ nearby, (fun u => envelope j*|q u j-c u j|) := by
      funext u
      simp only [nearError, Finset.sum_apply]
    rw [hEq]
    exact IntervalIntegrable.sum nearby (fun j hj => hWeightedInt j hj)
  have hB := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (c := |total-ref|))
    (hNearInt.add (intervalIntegrable_const (c := K))) hPoint
  have hNearBound : (∫ u in a..b, nearError u) ≤ L*ε*(b-a) := by
    change (∫ u in a..b, ∑ j ∈ nearby, envelope j*|q u j-c u j|) ≤ _
    rw [intervalIntegral.integral_finsetSum hWeightedInt]
    calc
      _ ≤ ∑ j ∈ nearby, envelope j*(ε*(b-a)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hLength).mp (hAverage j hj)) (hEnvelopeNonneg j hj)
      _ = (∑ j ∈ nearby, envelope j)*(ε*(b-a)) := by rw [Finset.sum_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hEnvelopeMass (by positivity)).trans_eq (by ring)
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hNearInt intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hB
  apply (mul_le_mul_iff_right₀ hLength).mp
  exact (hB.trans (add_le_add_left hNearBound _)).trans_eq (by dsimp only [K]; ring)

end LevyProbe
