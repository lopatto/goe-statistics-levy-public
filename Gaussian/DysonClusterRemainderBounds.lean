module

public import Gaussian.DysonClusterTaylorStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial bound for the cluster Taylor error on a bounded safe prefix. -/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace LevyProbe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem abs_dysonCluster_radius_delta_bounds (x b d : ι → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hx : ‖x‖ ≤ K) :
    let p := ‖b‖+‖d‖
    let A := 4*(Fintype.card ι:ℝ)*(K+1)
    let L := 2*dysonClusterCenteredDot x b
    let Δ := dysonClusterRadiusSq (x+b+d)-dysonClusterRadiusSq x
    let E := 2*dysonClusterCenteredDot b d+dysonClusterRadiusSq d
    |L| ≤ A*p ∧ |Δ| ≤ A*(p+p^2) ∧ |Δ-L| ≤ A*(p^2+‖d‖) ∧ |E| ≤ A*‖d‖*p := by
  intro p A L Δ E
  let C := 4*(Fintype.card ι:ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  have hA : A = C*(K+1) := rfl
  have hCK : C*K ≤ A := by rw [hA,mul_add,mul_one]; exact le_add_of_nonneg_right hC
  have hCA : C ≤ A := by rw [hA,mul_add,mul_one]; exact le_add_of_nonneg_left (mul_nonneg hC hK)
  have hp : 0 ≤ p := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbp : ‖b‖ ≤ p := le_add_of_nonneg_right (norm_nonneg _)
  have hL₂ (z w : ι → ℝ) : |2*dysonClusterCenteredDot z w| ≤ C*‖z‖*‖w‖ := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left (abs_dysonClusterCenteredDot_le z w) (by norm_num)).trans_eq (by unfold C; ring)
  have hX (w : ι → ℝ) : |2*dysonClusterCenteredDot x w| ≤ A*‖w‖ :=
    (hL₂ x w).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hx hC).trans hCK) (norm_nonneg _))
  have hL : |L| ≤ A*p :=
    (hX b).trans (mul_le_mul_of_nonneg_left hbp (hC.trans hCA))
  have hE₀ : |E| ≤ C*‖d‖*p := by
    unfold E
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (dysonClusterRadiusSq_nonneg d)]
    exact (add_le_add (hL₂ b d) (dysonClusterRadiusSq_le d)).trans_eq (by unfold p C; ring)
  have hE : |E| ≤ A*‖d‖*p := hE₀.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA (norm_nonneg _)) hp)
  have hNorm : ‖b+d‖ ≤ p := norm_add_le b d
  have hΔEq : Δ = 2*dysonClusterCenteredDot x (b+d)+dysonClusterRadiusSq (b+d) := by
    have h := dysonClusterRadiusSq_add x (b+d)
    unfold Δ
    rw [add_assoc]
    change dysonClusterRadiusSq (x+(b+d)) = _ at h
    rw [h]
    unfold dysonClusterCenteredDot
    ring
  have hΔ : |Δ| ≤ A*(p+p^2) := by
    rw [hΔEq]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (dysonClusterRadiusSq_nonneg (b+d))]
    have hL' := (hX (b+d)).trans (mul_le_mul_of_nonneg_left hNorm (hC.trans hCA))
    have hR : dysonClusterRadiusSq (b+d) ≤ A*p^2 :=
      (dysonClusterRadiusSq_le (b+d)).trans (mul_le_mul hCA
        (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) (sq_nonneg _) (hC.trans hCA))
    simpa only [mul_add] using add_le_add hL' hR
  have hTail : |Δ-L| ≤ A*(p^2+‖d‖) := by
    have hEq : Δ-L = dysonClusterRadiusSq b+2*dysonClusterCenteredDot x d+E := by
      unfold Δ L E
      rw [dysonClusterRadiusSq_step]
      ring
    rw [hEq]
    apply ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    rw [abs_of_nonneg (dysonClusterRadiusSq_nonneg b)]
    have hPoly : ‖b‖^2+‖d‖*p ≤ p^2 := by
      unfold p
      nlinarith only [mul_nonneg (norm_nonneg b) (norm_nonneg d)]
    calc
      _ ≤ C*‖b‖^2+A*‖d‖+(C*‖d‖*p) :=
        add_le_add (add_le_add (dysonClusterRadiusSq_le b) (hX d)) hE₀
      _ = C*(‖b‖^2+‖d‖*p)+A*‖d‖ := by ring
      _ ≤ A*p^2+A*‖d‖ := add_le_add
        (mul_le_mul hCA hPoly (by positivity) (hC.trans hCA)) le_rfl
      _ = _ := by ring
  exact ⟨hL,hΔ,hTail,hE⟩

/-- The one-step remainder contains only third-or-higher noise powers and
terms with at least one full drift increment and one noise or drift factor. -/
theorem abs_sub_dysonCluster_radius_taylorStep_le_polynomial {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (h₁ : ∀ x, |deriv f x| ≤ M) (h₂ : ∀ x, |deriv (deriv f) x| ≤ M)
    (h₃ : ∀ x, |iteratedDeriv 3 f x| ≤ M)
    (x b d : ι → ℝ) (hx : ‖x‖ ≤ K) :
    let R := dysonClusterRadiusSq x
    let R' := dysonClusterRadiusSq (x+b+d)
    let L := 2*dysonClusterCenteredDot x b
    let V := dysonClusterRadiusSq b
    let D := 2*dysonClusterCenteredDot x d
    let p := ‖b‖+‖d‖
    let A := 4*(Fintype.card ι:ℝ)*(K+1)
    |f R'-f R-deriv f R*(L+V+D)-deriv (deriv f) R*L^2/2| ≤
      M*(A^3*(p+p^2)^3/6 + A*‖d‖*p + A^2*(p^2+‖d‖)*(p+p^2)) := by
  intro R R' L V D p A
  let Δ := R'-R
  let E := 2*dysonClusterCenteredDot b d+dysonClusterRadiusSq d
  obtain ⟨hL,hΔ,hTail,hE⟩ := abs_dysonCluster_radius_delta_bounds x b d hK hx
  have hA : 0 ≤ A := by unfold A; positivity
  have hP : 0 ≤ p := by unfold p; positivity
  have hSum : |Δ+L| ≤ 2*A*(p+p^2) := by
    calc
      _ ≤ |Δ|+|L| := abs_add_le _ _
      _ ≤ A*(p+p^2)+A*p := add_le_add hΔ hL
      _ ≤ A*(p+p^2)+A*(p+p^2) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg p)) hA)
      _ = _ := by ring
  have hSq : |Δ^2-L^2|/2 ≤ A^2*(p^2+‖d‖)*(p+p^2) := by
    rw [show Δ^2-L^2 = (Δ-L)*(Δ+L) by ring,abs_mul]
    have hBound := mul_le_mul hTail hSum (abs_nonneg _) (by positivity : 0 ≤ A*(p^2+‖d‖))
    exact (div_le_div_of_nonneg_right hBound (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hCube : |Δ|^3/6 ≤ A^3*(p+p^2)^3/6 := by
    rw [← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hΔ 3) (by norm_num)
  exact (abs_sub_dysonCluster_radius_taylorStep_le hf h₁ h₂ h₃ x b d).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hCube hE) hSq) hM)

end LevyProbe
