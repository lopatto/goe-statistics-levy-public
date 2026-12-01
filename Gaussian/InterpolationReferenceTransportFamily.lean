module

public import Gaussian.InterpolationReferenceTransport
import Mathlib.MeasureTheory.Function.Floor

/-! Joint measurability of the mixed reference transport over the starting matrices and label. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The extended continuum-and-discrete reference transport remains measurable
when the central quantile path and the exterior particles vary with the sample. -/
theorem measurable_interpolationExtendedPath_family {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (lo hi : Fin n) {g : Ω × ℝ → ℝ} (hg : Measurable g)
    {z : Ω → Fin n → ℝ} (hz : Measurable z) :
    Measurable (fun u : Ω × ℝ => interpolationExtendedPath lo hi (fun x => g (u.1,x)) (z u.1) u.2) := by
  classical
  let f (u : Ω × ℝ) := ⌊u.2⌋₊
  have hf : Measurable f := Nat.measurable_floor.comp measurable_snd
  let P (j : Fin n) (u : Ω × ℝ) := if f u = j.val then z u.1 j else 0
  have hP (j : Fin n) : Measurable (P j) := Measurable.ite
    (hf (measurableSet_singleton j.val)) ((measurable_pi_apply j).comp (hz.comp measurable_fst))
    measurable_const
  let b (u : Ω × ℝ) := ∑ j, P j u
  have hb : Measurable b := Finset.measurable_sum _ fun j _ => hP j
  have hEq (u : Ω × ℝ) :
      b u = if h : f u < n then z u.1 ⟨f u,h⟩ else 0 := by
    by_cases h : f u < n
    · let j : Fin n := ⟨f u,h⟩
      unfold b
      rw [Finset.sum_eq_single j,dite_eq_left h]
      · change (if f u = j.val then z u.1 j else 0) = z u.1 j
        rw [ite_eq_left rfl]
      · intro k _ hk
        unfold P
        exact ite_eq_right fun he => hk (Fin.ext he.symm)
      · exact fun hh => (hh (Finset.mem_univ j)).elim
    · rw [dite_eq_right h]
      apply Finset.sum_eq_zero
      intro j _
      unfold P
      have hne : f u ≠ j.val := fun he => h (he.symm ▸ j.isLt)
      exact ite_eq_right hne
  have hI : MeasurableSet {u : Ω × ℝ | u.2 ∈ Icc (lo:ℝ) (hi:ℝ)} :=
    measurable_snd measurableSet_Icc
  have hM : Measurable (fun u : Ω × ℝ => if u.2 ∈ Icc (lo:ℝ) (hi:ℝ) then g u else b u) :=
    Measurable.ite hI hg hb
  have hFun : (fun u : Ω × ℝ => interpolationExtendedPath lo hi (fun x => g (u.1,x)) (z u.1) u.2) =
      fun u => if u.2 ∈ Icc (lo:ℝ) (hi:ℝ) then g u else b u := by
    funext u
    unfold interpolationExtendedPath
    rw [hEq]
  rw [hFun]
  exact hM

end LevyProbe
