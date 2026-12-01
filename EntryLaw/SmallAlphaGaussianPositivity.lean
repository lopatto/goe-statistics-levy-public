module

public import EntryLaw.SmallAlphaGammaEvent

/-! Almost-sure positivity of the Gaussian-marked source profile on all angles. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace LevyProbe

/-- One nonzero active Gaussian mark makes the real part positive at every angle. -/
theorem gaussianAngularMinorProfile_re_pos_of_nonzero {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) {n : ℕ} (hn : 0 < n) (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (g : {j : Fin n // j ≠ i} → ℝ) (x : UpperEntries n) (j₀ : {j : Fin n // j ≠ i})
    (hj₀ : g j₀ ≠ 0) (a : AngularSegment) :
    0 < ((gaussianAngularMinorProfile hα hs x i E η hη g).1 a).re := by
  let J := {j : Fin n // j ≠ i}
  let X := zeroSites x {i}
  let A (j : J) := rotatedDiagonalResolvent X j E η hη
  let B (j : J) := angularPairing (A j : ℂ) (normalizedAngularDirection a)
  let β := α/2
  have hβ : 0 < β := half_pos hα.1
  have hβ₁ : β < 1 := by dsimp only [β]; linarith [hα.2]
  have hσ := stableScale_pos hα
  have hR (j : J) : 0 < (B j).re := by
    rw [show (B j).re = (A j : ℂ).re from re_angularPairing_normalizedAngularDirection _ _]
    change 0 < (-Complex.I * diagonalResolvent X j E η).re
    simpa only [neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] using diagonalResolvent_im_pos X j E η hη
  have hP (j : J) : 0 < ((B j)^((β : ℝ) : ℂ)).re := by
    have hcos : 0 < Real.cos (Real.pi*β/2) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · nlinarith [mul_pos Real.pi_pos hβ]
      · nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hβ₁)]
    exact (mul_pos hcos (Real.rpow_pos_of_pos (hR j) β)).trans_le
      (re_cpow_real_ge_cos_mul_re_rpow hβ hβ₁ (hR j).le)
  change 0 < (angularProfileValueEval a (gaussianAngularMinorProfile hα hs x i E η hη g)).re
  rw [gaussianAngularMinorProfile,angularProfileValueEval_normalizedGaussianAngularProfilePair]
  change 0 < (stableRowGaussianArgument α (stableScale α) n B g).re
  rw [stableRowGaussianArgument,Complex.re_ofReal_mul]
  refine mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two β)
    (Real.rpow_pos_of_pos hσ α)) (Nat.cast_pos.mpr hn)) ?_
  show 0 < Complex.reCLM (∑ j : J, (B j)^((β : ℝ) : ℂ)*((|g j|^α : ℝ) : ℂ))
  rw [map_sum]
  have hRe (j : J) : Complex.reCLM ((B j)^((β : ℝ) : ℂ)*((|g j|^α : ℝ) : ℂ)) =
      ((B j)^((β : ℝ) : ℂ)).re*|g j|^α := by
    change (((B j)^((β : ℝ) : ℂ))*((|g j|^α : ℝ) : ℂ)).re = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  simp_rw [hRe]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hP j).le (Real.rpow_nonneg (abs_nonneg _) _))
    ⟨j₀,Finset.mem_univ _,mul_pos (hP j₀) (Real.rpow_pos_of_pos (abs_pos.mpr hj₀) α)⟩

/-- `psiidentity`'s Gaussian argument lies in the strict positive domain almost
surely, with the event simultaneous in the angle and under the actual product law. -/
theorem ae_gaussianAngularMinorProfile_re_pos {α s : ℝ} (hα : α ∈ Ioo 0 2)
    (hs : 0 < s) {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (E η : ℝ) (hη : 0 < η)
    (Q : Measure (UpperEntries n)) [IsProbabilityMeasure Q] :
    let G := Measure.pi (fun _ : {j : Fin n // j ≠ i} => gaussianReal 0 1)
    ∀ᵐ gx ∂G.prod Q, ∀ a : AngularSegment,
      0 < ((gaussianAngularMinorProfile hα hs gx.2 i E η hη gx.1).1 a).re := by
  intro G
  have hn₀ : 0 < n := by omega
  have hn₁ : 1 < n := by omega
  let i₀ : Fin n := ⟨0,hn₀⟩
  let i₁ : Fin n := ⟨1,hn₁⟩
  have hne : i₁ ≠ i₀ := by
    intro h
    have hV := congrArg Fin.val h
    exact one_ne_zero hV
  have h : ∃ j : Fin n, j ≠ i := by
    by_cases h₀ : i₀ = i
    · exact ⟨i₁,h₀ ▸ hne⟩
    · exact ⟨i₀,h₀⟩
  obtain ⟨j,hj⟩ := h
  let J := {j : Fin n // j ≠ i}
  let j₀ : J := ⟨j,hj⟩
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hZero : ∀ᵐ y ∂gaussianReal 0 1, y ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff,Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := gaussianReal 0 1) (0 : ℝ))
  have hG : ∀ᵐ g ∂G, g j₀ ≠ 0 :=
    (measurePreserving_eval (fun _ : J => gaussianReal 0 1) j₀).quasiMeasurePreserving.ae hZero
  have hProd := (measurePreserving_fst (μ := G) (ν := Q)).quasiMeasurePreserving.ae hG
  exact hProd.mono fun gx hx a =>
    gaussianAngularMinorProfile_re_pos_of_nonzero hα hs hn₀ i E η hη gx.1 gx.2 j₀ hx a

end LevyProbe
