module

public import Gaussian.GOEClassicalBulkRankRigidity
public import Gaussian.GOESpectralPoissonAnchors
public import Gaussian.SemicircleGlobalRankEnvelope

/-! One GOE starting event supplies both the exact local ranks and the global Poisson data. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The independent Gaussian comparison spectrum has the exact semicircle
rank matching, broad Poisson upper bound and global centered rank envelope. -/
theorem exists_eventually_goe_initialInterpolationData {β D : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∃ good : Set (UpperEntries n), MeasurableSet good ∧
      (goe n).real goodᶜ ≤ (n : ℝ)^(-D) ∧ ∀ M ∈ good,
        (∀ i : Fin n, ∀ γ p : ℝ, |γ| ≤ 1/2 → p ∈ Icc (0 : ℝ) 1 →
          semicircleCumulativeMass γ = ((i : ℝ)+p)/(n : ℝ) →
          |ascendingGOEEigenvalue M i-γ| ≤ (n : ℝ)^(β-1)) ∧
        (∀ z : ℂ, (n : ℝ)^(β-1) ≤ z.im → (stieltjesVector (ascendingGOEEigenvalue M) z).im ≤ 3) ∧
        (∀ i : Fin n, |ascendingGOEEigenvalue M i| ≤
          C*(|(i : ℝ)-(((n-1)/2 : ℕ) : ℝ)|/(n : ℝ)+(n : ℝ)^(β-1))) := by
  let Q := D+2
  obtain ⟨C,hC,hEnv⟩ := exists_eventually_goe_rank_envelope hβ hβ₁ Q
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_goe_classicalBulkRankRigidity hβ hβ₁ Q,
    eventually_exists_goe_broadPoisson_upper hβ Q,hEnv,eventually_ge_atTop (2 : ℕ)]
    with n hR hP hEn hn
  obtain ⟨R,hRm,hRT,hR⟩ := hR
  obtain ⟨P,hPm,hPT,hP⟩ := hP
  obtain ⟨B,hBm,hBT,hEn⟩ := hEn
  let N : ℝ := n
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast hn
  have hN : 0 < N := by linarith only [hN₂]
  refine ⟨R∩(P∩B),hRm.inter (hPm.inter hBm),?_,fun M hM =>
    ⟨hR M hM.1,hP M hM.2.1,hEn M hM.2.2⟩⟩
  simp only [compl_inter]
  refine (measureReal_union_le _ _).trans ((add_le_add hRT ((measureReal_union_le _ _).trans
    (add_le_add hPT hBT))).trans ?_)
  change N^(-Q)+(N^(-Q)+N^(-Q)) ≤ N^(-D)
  have he : N^(-Q) = N^(-D)/N^2 := by
    unfold Q
    rw [show -(D+2) = -D-2 by ring,Real.rpow_sub hN,Real.rpow_two]
  rw [he,← add_div,← add_div,div_le_iff₀ (sq_pos_of_pos hN)]
  have hSq : (3 : ℝ) ≤ N^2 := (by norm_num : (3 : ℝ) ≤ 2^2).trans
    (pow_le_pow_left₀ (by norm_num) hN₂ 2)
  nlinarith only [mul_le_mul_of_nonneg_right hSq (show 0 ≤ N^(-D) by positivity)]

end LevyProbe
