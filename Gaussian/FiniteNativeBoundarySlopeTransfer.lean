module

public import Gaussian.FiniteFreeBoundaryDerivative
public import Gaussian.NativeGaussianSlope

/-! Transfer of the diagonal slope to the physical real-axis eigenvalue enumeration. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace LevyProbe

theorem inversePoleProductAverage_diagonal_eq_eigenvalue {n : ℕ} (u : UpperEntries n)
    (hDiag : ∀ i j, i ≠ j → symmetricFill u i j = 0) {w : ℂ} (hw : 0 < w.im) :
    inversePoleProductAverage (fun i => symmetricFill u i i) w w =
      inversePoleProductAverage (eigenvalue u) w w := by
  let d := fun i => symmetricFill u i i
  have hEq : stieltjesVector (eigenvalue u) =ᶠ[𝓝 w] stieltjesVector d := by
    filter_upwards [(Complex.continuous_im.continuousAt (x := w)).eventually (lt_mem_nhds hw)]
      with z hz
    have hA := traceResolvent_eq_stieltjesVector u z.re z.im
    have hB := traceResolvent_eq_diagonalStieltjesVector u hDiag hz
    rw [Complex.re_add_im] at hA
    exact hA.symm.trans hB
  have hV := (hasDerivAt_stieltjesVector_complex d hw).congr_of_eventuallyEq hEq
  exact hV.unique (hasDerivAt_stieltjesVector_complex (eigenvalue u) hw)

theorem characteristicSlope_eq_one_sub_inversePoleProductAverage
    {ι : Type*} [Fintype ι] (v : ι → ℝ) (t : ℝ) (w : ℂ) :
    characteristicSlope v t w = 1-(t : ℂ)*inversePoleProductAverage v w w := by
  unfold characteristicSlope inversePoleProductAverage
  push_cast
  simp only [pow_two,div_eq_mul_inv,mul_assoc]

/-- The positive-height explicit subordinate argument equals the physical
closed-half-plane branch used to take its real limit. -/
theorem freeBranchPoint_eq_subordinatePoint_native {n : ℕ} [Nonempty (Fin n)]
    (u : UpperEntries n) {t E η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    freeBranchPoint (eigenvalue u) ht ((E : ℂ)+(η : ℂ)*Complex.I) =
      subordinatePoint u t E η := by
  let z := (E : ℂ)+(η : ℂ)*Complex.I
  let w := freeBranchPoint (eigenvalue u) ht z
  have hn : 0 < n := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin n))).isLt
  have hz : 0 ≤ z.im := by
    simpa only [z,Complex.add_im,Complex.ofReal_im,Complex.im_ofReal_mul,Complex.I_im,mul_one,zero_add] using hη.le
  have hChar : w-(t : ℂ)*stieltjesVector (eigenvalue u) w = z :=
    characteristic_freeBranchPoint (eigenvalue u) ht hz
  have hM : stieltjesVector (eigenvalue u) w = freeStieltjes u t E η :=
    stieltjesVector_freeBranchPoint_eq_freeStieltjes hn u ht hη
  rw [hM] at hChar
  change w = z+(t : ℂ)*freeStieltjes u t E η
  exact sub_eq_iff_eq_add.mp hChar

/-- A lower stability bound at positive external heights persists on the
real boundary whenever its internal height remains positive. -/
theorem re_freeBranchStability_boundary_ge_of_eventually
    {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) {t : ℝ} (ht : 0 < t) (E b : ℝ)
    (hw : 0 < (freeBranchPoint v ht (E : ℂ)).im)
    (hBound : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      b ≤ ((1 : ℂ)-(t : ℂ)*inversePoleProductAverage v
        (freeBranchPoint v ht ((E : ℂ)+(η : ℂ)*Complex.I))
        (freeBranchPoint v ht ((E : ℂ)+(η : ℂ)*Complex.I))).re) :
    b ≤ ((1 : ℂ)-(t : ℂ)*inversePoleProductAverage v (freeBranchPoint v ht (E : ℂ))
      (freeBranchPoint v ht (E : ℂ))).re := by
  let w := fun η : ℝ => freeBranchPoint v ht ((E : ℂ)+(η : ℂ)*Complex.I)
  have hW : Continuous w := (continuous_freeBranchPoint v ht).comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hW₀ : w 0 = freeBranchPoint v ht (E : ℂ) := by simp [w]
  have hY : 0 < (w 0).im := by rw [hW₀]; exact hw
  have hK₀ := ((hasDerivAt_inversePoleProductAverage_diag v hY).continuousAt).tendsto.comp
    (hW.continuousAt (x := (0 : ℝ))).tendsto
  have hK : ContinuousAt (fun η => inversePoleProductAverage v (w η) (w η)) (0 : ℝ) := hK₀
  have hC : ContinuousAt (fun η => (1 : ℂ)-(t : ℂ)*inversePoleProductAverage v (w η) (w η))
      (0 : ℝ) := continuousAt_const.sub (continuousAt_const.mul hK)
  have hLim := (Complex.continuous_re.continuousAt.comp hC).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h := ge_of_tendsto hLim hBound
  simpa only [Function.comp_apply,hW₀] using h

end LevyProbe
