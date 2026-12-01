module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Continuous reciprocal extensions and exhaustion of finite continuous drift caps. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- A continuous reciprocal that agrees with the true reciprocal above a
positive gap and is bounded by the inverse cap. -/
def shortRangeCappedReciprocal (g z : ℝ) : ℝ := z / max (g^2) (z^2)

theorem continuous_shortRangeCappedReciprocal {g : ℝ} (hg : 0 < g) :
    Continuous (shortRangeCappedReciprocal g) := by
  unfold shortRangeCappedReciprocal
  exact continuous_id.div (continuous_const.max (continuous_id.pow 2))
    (fun x => (lt_of_lt_of_le (by positivity : 0 < g^2) (le_max_left _ (x^2))).ne')

theorem shortRangeCappedReciprocal_eq_inv {g z : ℝ} (hg : 0 < g) (hz : g ≤ |z|) :
    shortRangeCappedReciprocal g z = z⁻¹ := by
  have h := pow_le_pow_left₀ hg.le hz 2
  rw [sq_abs] at h
  have hz₀ : z ≠ 0 := by
    intro hz₀
    exact hg.not_ge (by simpa only [hz₀,abs_zero] using hz)
  rw [shortRangeCappedReciprocal,max_eq_right h]
  field_simp

theorem abs_shortRangeCappedReciprocal_le {g : ℝ} (hg : 0 < g) (z : ℝ) :
    |shortRangeCappedReciprocal g z| ≤ g⁻¹ := by
  have hden : 0 < max (g^2) (z^2) :=
    (by positivity : 0 < g^2).trans_le (le_max_left ..)
  rw [shortRangeCappedReciprocal,abs_div,abs_of_pos hden,
    div_le_iff₀ hden,inv_mul_eq_div,le_div_iff₀ hg]
  rcases le_total |z| g with h | h
  · exact (mul_le_mul_of_nonneg_right h hg.le).trans (by
      simpa only [pow_two] using le_max_left (g*g) (z*z))
  · exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (by
      rw [← pow_two,sq_abs]
      exact le_max_right ..)

/-- The uniformly capped events exhaust the joint path event on a compact
interval whenever the finitely many drifts are almost surely continuous. -/
theorem measure_shortRange_crossing_le_remove_driftCaps {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {C : ℝ≥0∞} {a b : ℝ}
    (D : ℝ → ι → Ω → ℝ) (A : Set Ω)
    (hD : ∀ᵐ w ∂P, ∀ i, ContinuousOn (fun s => D s i w) (Icc a b))
    (hA : ∀ n : ℕ, P (A ∩ {w | ∀ i s, s ∈ Icc a b → |D s i w| ≤ (n:ℝ)}) ≤ C) :
    P A ≤ C := by
  classical
  let E (n : ℕ) := A ∩ {w | ∀ i s, s ∈ Icc a b → |D s i w| ≤ (n:ℝ)}
  have hExhaust : ∀ᵐ w ∂P, w ∈ A → w ∈ ⋃ n, E n := by
    filter_upwards [hD] with w hc hw
    have hBound (i : ι) : ∃ M : ℝ, ∀ s ∈ Icc a b, ‖D s i w‖ ≤ M :=
      isCompact_Icc.exists_bound_of_continuousOn (hc i)
    choose M hM using hBound
    obtain ⟨n,hn⟩ := exists_nat_gt (∑ i, |M i|)
    refine mem_iUnion.mpr ⟨n,hw,?_⟩
    intro i s hs
    have hi : |D s i w| ≤ M i := by simpa only [Real.norm_eq_abs] using hM i s hs
    exact hi.trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun j => |M j|)
        (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)).trans (le_of_lt hn)))
  have hMono : Monotone E := by
    intro n m hnm w hw
    refine ⟨hw.1,fun i s hs => (hw.2 i s hs).trans ?_⟩
    exact_mod_cast hnm
  refine (measure_mono_ae hExhaust).trans ?_
  rw [hMono.measure_iUnion]
  exact iSup_le hA

end LevyProbe
