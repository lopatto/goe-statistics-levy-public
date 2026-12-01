module

public import Gaussian.ShortRangeComparisonActualAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison-annulus defects in the optimized time envelope. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LevyProbe

/-- The explicit bulk quadrature and one-cell cutoff errors are
controlled by the rigidity width over the near radius and the near
radius over the spatial smoothing width. -/
theorem shortRangeComparison_annular_defects_le_envelope
    {mesh rigidity radius smoothing height density B M₁ M₂ Q R C : ℝ}
    (hMesh : 0 ≤ mesh) (hRigid : 0 ≤ rigidity) (hRadius : 0 < radius) (hMeshRadius : mesh ≤ radius)
    (hSmooth : 0 < smoothing) (hH : 0 ≤ height) (hDensity : 0 ≤ density)
    (h₁ : 0 ≤ M₁) (h₂ : 0 ≤ M₂)
    (hGrad : M₁ ≤ B * (height / smoothing)) (hHess : M₂ ≤ B * (height / smoothing^2))
    (hQ : Q ≤ density * (2 * ((12 * M₁ * (2 * rigidity) + 3 * M₁ * mesh) / radius) + 2 * M₂ * radius) +
      2 * density * M₂ * mesh)
    (hR : R ≤ density * (4 * (2 * rigidity) / radius))
    (hC₁ : 48 * density * B ≤ C) (hC₂ : 6 * density * B ≤ C) (hC₃ : 8 * density ≤ C) :
    Q ≤ C * (((rigidity + mesh) / radius) * (height / smoothing) +
      (radius / smoothing) * (height / smoothing)) ∧ R ≤ C * ((rigidity + mesh) / radius) := by
  let w := rigidity + mesh
  let H := height / smoothing
  have hw : 0 ≤ w := add_nonneg hRigid hMesh
  have hH₀ : 0 ≤ H := div_nonneg hH hSmooth.le
  have hA : (12 * M₁ * (2 * rigidity) + 3 * M₁ * mesh) ≤ 24 * M₁ * w := by
    dsimp only [w]
    nlinarith only [mul_nonneg h₁ hMesh]
  have hWidth : density * (2 * ((12 * M₁ * (2 * rigidity) + 3 * M₁ * mesh) / radius)) ≤
      C * ((w / radius) * H) := by
    calc
      _ ≤ density * (2 * (24 * M₁ * w / radius)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hRadius.le) (by norm_num)) hDensity
      _ = 48 * density * (w / radius) * M₁ := by simp only [div_eq_mul_inv]; ring
      _ ≤ 48 * density * (w / radius) * (B * H) :=
        mul_le_mul_of_nonneg_left hGrad (by positivity)
      _ = (48 * density * B) * ((w / radius) * H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ (by positivity)
  have hCurvature : density * (2 * M₂ * radius) + 2 * density * M₂ * mesh ≤
      C * ((radius / smoothing) * H) := by
    calc
      _ ≤ 6 * density * radius * M₂ := by
        nlinarith only [mul_le_mul_of_nonneg_left hMeshRadius (by positivity : 0 ≤ 2 * density * M₂),
          show 0 ≤ density * radius * M₂ by positivity]
      _ ≤ 6 * density * radius * (B * (height / smoothing^2)) :=
        mul_le_mul_of_nonneg_left hHess (by positivity)
      _ = (6 * density * B) * ((radius / smoothing) * H) := by
        dsimp only [H]; simp only [div_eq_mul_inv,pow_two,mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ (by positivity)
  constructor
  · have h := add_le_add hWidth hCurvature
    change Q ≤ C * ((w / radius) * H + (radius / smoothing) * H)
    linear_combination hQ + h
  · change R ≤ C * (w / radius)
    calc
      _ ≤ (8 * density) * (rigidity / radius) := hR.trans_eq (by simp only [div_eq_mul_inv]; ring)
      _ ≤ (8 * density) * (w / radius) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right hMesh) hRadius.le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₃ (by positivity)

end LevyProbe
