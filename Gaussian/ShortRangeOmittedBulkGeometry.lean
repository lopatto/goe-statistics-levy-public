module

public import Gaussian.ShortRangeCanonicalOmittedForce

/-! The actual empirical observation stays in the original trace and far-cell corridor. -/

@[expose] public section

set_option autoImplicit false

open Set

namespace LevyProbe

/-- A rigid particle in the canonical interior also lies in the trace
window used by the original Gaussian estimate. -/
theorem shortRange_native_rigid_energy_mem
    {x γ E R err traceLeft traceRight : ℝ} (hGamma : γ ∈ Icc (E-R) (E+R))
    (hRigid : |x-γ| ≤ err) (hErr : err ≤ R)
    (hLeft : traceLeft ≤ E-2*R) (hRight : E+2*R ≤ traceRight) :
    |x-E| ≤ 2*R ∧ x ∈ Icc traceLeft traceRight := by
  have hγ : |γ-E| ≤ R := abs_le.mpr ⟨by linarith only [hGamma.1],by linarith only [hGamma.2]⟩
  have hX : |x-E| ≤ 2*R := calc
    _ = |(x-γ)+(γ-E)| := by congr 1; ring
    _ ≤ |x-γ|+|γ-E| := abs_add_le _ _
    _ ≤ 2*R := by linarith only [hRigid,hErr,hγ]
  obtain ⟨hNearL,hNearR⟩ := abs_le.mp hX
  have hXLeft : E-2*R ≤ x := by linarith only [hNearL]
  have hXRight : x ≤ E+2*R := by linarith only [hNearR]
  exact ⟨hX,⟨hLeft.trans hXLeft,hXRight.trans hRight⟩⟩

/-- The original rank-spacing lower bound at two distant canonical
labels separates the whole small cutoff row from the far matching cells. -/
theorem shortRange_omitted_far_anchors_from_classical_spacing
    {n : ℕ} (γ : Fin n → ℝ) (hΓ : Monotone γ) (a origin b : Fin n)
    (ha : a ≤ origin) (hb : origin ≤ b) {x N C G : ℝ} (hN : 0 < N) (hC : 0 < C)
    (hX : |x-γ origin| ≤ G)
    (hLeft : (N*C)*(3*G) ≤ (Nat.dist a.val origin.val:ℝ))
    (hRight : (N*C)*(3*G) ≤ (Nat.dist b.val origin.val:ℝ))
    (hSpacingL : (Nat.dist a.val origin.val:ℝ) ≤ (N*C)*|γ a-γ origin|)
    (hSpacingR : (Nat.dist b.val origin.val:ℝ) ≤ (N*C)*|γ b-γ origin|) :
    γ a+2*G ≤ x ∧ x ≤ γ b-2*G := by
  have hNC := mul_pos hN hC
  have hL : 3*G ≤ |γ a-γ origin| :=
    le_of_mul_le_mul_left (hLeft.trans hSpacingL) hNC
  have hR : 3*G ≤ |γ b-γ origin| :=
    le_of_mul_le_mul_left (hRight.trans hSpacingR) hNC
  rw [abs_of_nonpos (sub_nonpos.mpr (hΓ ha))] at hL
  rw [abs_of_nonneg (sub_nonneg.mpr (hΓ hb))] at hR
  obtain ⟨hXL,hXR⟩ := abs_le.mp hX
  exact ⟨by linarith only [hL,hXL],by linarith only [hR,hXR]⟩

end LevyProbe
