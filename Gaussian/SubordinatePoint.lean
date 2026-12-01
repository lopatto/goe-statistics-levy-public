module

public import Gaussian.Boundary

/-! The characteristic shift for a deterministic regular initial matrix. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- `gijtgi`: the characteristic argument in the initial resolvent. -/
def subordinatePoint {n : ℕ} (x : UpperEntries n) (s E η : ℝ) : ℂ :=
  (E : ℂ) + (η : ℂ) * Complex.I + (s : ℂ) * freeStieltjes x s E η

/-- `gijtgi`: the imaginary height of the initial argument. -/
theorem subordinatePoint_im {n : ℕ} (x : UpperEntries n) (s E η : ℝ) :
    (subordinatePoint x s E η).im = η + s * (freeStieltjes x s E η).im := by
  simp [subordinatePoint, Complex.add_im, Complex.mul_im]

/-- `gijtgi`: the real part of the initial argument. -/
theorem subordinatePoint_re {n : ℕ} (x : UpperEntries n) (s E η : ℝ) :
    (subordinatePoint x s E η).re = E + s * (freeStieltjes x s E η).re := by
  simp [subordinatePoint, Complex.add_re, Complex.mul_re]

/-- `gijtgi`: the perturbed transform is the initial transform at the shifted argument. -/
theorem freeStieltjes_eq_stieltjesVector_subordinatePoint {n : ℕ}
    (hn : 0 < n) (x : UpperEntries n) {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    freeStieltjes x s E η = stieltjesVector (eigenvalue x) (subordinatePoint x s E η) := by
  have h := (freeStieltjes_isSubordination hn x (E := E) hs hη).2
  rw [traceResolvent_eq_stieltjesVector] at h
  convert h using 2
  exact Complex.ext (by simp [subordinatePoint_re, Complex.add_re, Complex.mul_re])
    (by simp [subordinatePoint_im, Complex.add_im, Complex.mul_im])

/-- `gijtgi`: the perturbed transform obeys the usual resolvent norm bound.
This gives the deterministic initialization at a fixed positive height. -/
theorem freeStieltjes_norm_le_inv_height {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s E η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    ‖freeStieltjes x s E η‖ ≤ η⁻¹ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have him := (freeStieltjes_isSubordination hn x (E := E) hs hη).1
  have hheight : η ≤ (subordinatePoint x s E η).im := by
    rw [subordinatePoint_im]
    linarith [mul_nonneg hs him.le]
  rw [freeStieltjes_eq_stieltjesVector_subordinatePoint hn x hs hη]
  exact (stieltjesVector_norm_le (eigenvalue x) (hη.trans_le hheight)).trans
    ((inv_le_inv₀ (hη.trans_le hheight) hη).2 hheight)

/-- `gijtgi`: at fixed real energy the positive-height branch is continuous. -/
theorem continuousOn_freeStieltjes_fixedEnergy {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    ContinuousOn (fun η => freeStieltjes x s E η) (Ioi 0) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let path (η : ℝ) : ClosedUpperHalfPlane :=
    ⟨(E : ℂ) + ((max η 0 : ℝ) : ℂ) * Complex.I, by simp [Complex.mul_im]⟩
  have hp : Continuous path :=
    (continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_id.max continuous_const)).mul continuous_const)).subtype_mk _
  refine ((continuous_stieltjesOnClosedHalfPlane (eigenvalue x) hs).comp hp).continuousOn.congr ?_
  intro η hη
  have hp_eq : path η = ⟨(E : ℂ) + (η : ℂ) * Complex.I,
      by simpa [Complex.mul_im] using (show 0 < η from hη).le⟩ := by
    apply Subtype.ext
    simp [path, max_eq_left (show 0 < η from hη).le]
  dsimp only [Function.comp_apply]
  rw [hp_eq]
  exact (stieltjesOnClosedHalfPlane_eq_freeStieltjes hn x hs hη).symm

end LevyProbe
