module

public import Gaussian.DysonPaddedRegularity

/-! The centered broad Poisson bounds through both native rank embeddings. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Center the enlarged spectrum and compress energies by the native-to-padded
size ratio. Ghosts retain their fixed outer positions before centering. -/
def dysonPaddedCenteredInput {n : ℕ} (center : Fin (n+1)) (outer gap E : ℝ)
    (x : Fin (n+1) → ℝ) (j : Fin (2*n+1)) : ℝ :=
  dysonPaddedEnergyScale n*(dysonPaddedStart center outer gap x j-E)

/-- Every positive height on the centered column retains the native lower
bound and has a uniform upper perturbation from the outer ghost atoms. -/
theorem im_dysonPaddedCenteredInput_bounds {n : ℕ} (center : Fin (n+1))
    (x : Fin (n+1) → ℝ) {outer gap E η lower upper : ℝ}
    (hGap : 0 ≤ gap) (hOuter : |E| < outer) (hη : 0 ≤ η) :
    let a := dysonPaddedEnergyScale n
    let u : ℂ := ⟨0,η/a⟩
    let X (i : Fin (n+1)) := x i-E
    lower ≤ (stieltjesVector X u).im →
    (stieltjesVector X u).im ≤ upper →
    lower ≤ (stieltjesVector (dysonPaddedCenteredInput center outer gap E x) ⟨0,η⟩).im ∧
      (stieltjesVector (dysonPaddedCenteredInput center outer gap E x) ⟨0,η⟩).im
        ≤ upper+((n:ℝ)/((n+1:ℕ):ℝ))*(outer-|E|)⁻¹ := by
  intro a u X hLower hUpper
  let y (j : Fin (2*n+1)) := dysonPaddedStart center outer gap x j-E
  have ha : 0 < a := dysonPaddedEnergyScale_pos n
  have hu : 0 ≤ u.im := div_nonneg hη ha.le
  have hDist : 0 < outer-|E| := sub_pos.2 hOuter
  have hG (i : Fin n) : outer-|E| ≤ |y (dysonPaddedGhostRank center i)-u.re| := by
    change outer-|E| ≤ |dysonPaddedStart center outer gap x (dysonPaddedGhostRank center i)-E-0|
    rw [sub_zero]
    exact (sub_le_sub_right (abs_dysonPaddedStart_ghost_ge center
      ((abs_nonneg _).trans hOuter.le) hGap x i) _).trans (abs_sub_abs_le_abs_sub _ _)
  have hNative : y ∘ dysonPaddedRank center = X := by
    funext i
    change dysonPaddedStart center outer gap x (dysonPaddedRank center i)-E = x i-E
    rw [dysonPaddedStart_native]
  have hA : (a:ℂ)*u = ⟨0,η⟩ := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      change a*0 = 0
      exact mul_zero _
    · rw [Complex.im_ofReal_mul]
      change a*(η/a) = η
      field_simp
  have hTrace := stieltjesVector_dysonPadded_dilated_eq center y u
  change stieltjesVector (dysonPaddedCenteredInput center outer gap E x) ((a:ℂ)*u) =
    stieltjesVector (y ∘ dysonPaddedRank center) u+(a:ℂ)⁻¹*dysonPaddedGhostTrace center y u at hTrace
  rw [hA,hNative] at hTrace
  have hGhost₀ := (im_dysonPaddedGhostTrace_bounds center y u hu hDist hG).1
  have hGhost := (Complex.abs_im_le_norm (dysonPaddedGhostTrace center y u)).trans
    (norm_dysonPaddedGhostTrace_le center y u hDist hG)
  rw [abs_of_nonneg hGhost₀] at hGhost
  have hCoeff : a⁻¹*((n:ℝ)/((2*n+1:ℕ):ℝ)) = (n:ℝ)/((n+1:ℕ):ℝ) := by
    dsimp [a,dysonPaddedEnergyScale]
    have hN : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have hm : (0:ℝ) < ((2*n+1:ℕ):ℝ) := by positivity
    field_simp
  rw [hTrace,Complex.add_im,← Complex.ofReal_inv,Complex.im_ofReal_mul]
  exact ⟨hLower.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 ha.le) hGhost₀)),
    add_le_add hUpper ((mul_le_mul_of_nonneg_left hGhost (inv_nonneg.2 ha.le)).trans_eq (by
      rw [← mul_assoc,hCoeff]))⟩

end LevyProbe
