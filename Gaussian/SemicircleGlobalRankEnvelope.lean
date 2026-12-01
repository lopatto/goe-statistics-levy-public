module

public import Gaussian.GOECentralRankApproximation
public import Gaussian.GOEWeylDisplacement

/-! The global GOE count event gives a uniform centered rank envelope. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- Near the central mass use the inverse-density spacing estimate. For a
label outside that central region the spectral norm cap suffices. -/
theorem exists_abs_le_semicircle_rank_envelope :
    ∃ C > 0, ∀ {x q e : ℝ}, 0 ≤ e → e < 1/(4*Real.pi) → |x| ≤ 3 →
      |semicircleCumulativeMass x-(1/2+q)| ≤ e → |x| ≤ C*(|q|+e) := by
  obtain ⟨K,hK,hGrid⟩ := exists_abs_sub_semicircleCenterGrid_le_of_rank_error
  let C := max (K+(semicircleDensity 0)⁻¹) (12*Real.pi)
  have hP : 0 < semicircleDensity 0 := semicircleDensity_pos_of_abs_lt_two (by norm_num)
  refine ⟨C,(mul_pos (by norm_num : (0 : ℝ) < 12) Real.pi_pos).trans_le (le_max_right _ _),?_⟩
  intro x q e he hE hCap hError
  by_cases hNear : |q| < 1/(4*Real.pi)
  · have hUnit : 1/(4*Real.pi) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith only [Real.pi_gt_three]
    have hHalf : e+|q| < 1/(2*Real.pi) := by
      have he := add_lt_add hE hNear
      exact he.trans_eq (by ring)
    have hGrid := hGrid he (hE.le.trans hUnit.le) hHalf hError
    have hQ : q^2 ≤ |q| := by
      rw [← sq_abs q,pow_two]
      exact mul_le_of_le_one_right (abs_nonneg q) (hNear.trans hUnit).le
    have hX : |x| ≤ K*(e+q^2)+|q| *(semicircleDensity 0)⁻¹ := by
      have he : x = (x-q/semicircleDensity 0)+q/semicircleDensity 0 := by ring
      conv_lhs => rw [he]
      exact (abs_add_le _ _).trans (add_le_add hGrid (by rw [abs_div,abs_of_pos hP,div_eq_mul_inv]))
    refine hX.trans ?_
    have hQ' := mul_le_mul_of_nonneg_left (add_le_add_left hQ e) hK.le
    have hExtra := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he : |q| ≤ |q|+e) (inv_nonneg.mpr hP.le)
    refine (by linarith only [hQ',hExtra] : K*(e+q^2)+|q| *(semicircleDensity 0)⁻¹ ≤
      (K+(semicircleDensity 0)⁻¹)*(|q|+e)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hQ : 1/(4*Real.pi) ≤ |q| := le_of_not_gt hNear
    have hBig := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 12*Real.pi)
    have heq : (12*Real.pi)*(1/(4*Real.pi)) = 3 := by field_simp [Real.pi_ne_zero] <;> norm_num
    rw [heq] at hBig
    exact hCap.trans (hBig.trans (mul_le_mul (le_max_right _ _)
      (le_add_of_nonneg_right he) (abs_nonneg _) (by positivity)))

/-- The same probability event controls every actual GOE label relative
to the central rank, including the outermost eigenvalues. -/
theorem exists_eventually_goe_rank_envelope {ξ : ℝ} (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (D : ℝ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∃ G : Set (UpperEntries n), MeasurableSet G ∧
      (goe n).real Gᶜ ≤ (n : ℝ)^(-D) ∧
      ∀ M ∈ G, ∀ i : Fin n,
        |ascendingGOEEigenvalue M i| ≤
          C*(|(i : ℝ)-(((n-1)/2 : ℕ) : ℝ)|/(n : ℝ)+(n : ℝ)^(ξ-1)) := by
  obtain ⟨C,hC,hEnvelope⟩ := exists_abs_le_semicircle_rank_envelope
  have hSmall := ((tendsto_rpow_neg_atTop (sub_pos.mpr hξ₁)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).eventually_lt_const
      (by positivity : 0 < 1/(4*Real.pi))
  have hR := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D+1) (7/300) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_exists_goe_global_count_discrepancy_le hξ (D+1),eventually_ge_atTop (2 : ℕ),
    hSmall,hR.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with n hCount hn hSmall hR
  obtain ⟨B,hB,hTail,hCounts⟩ := hCount
  let N : ℝ := n
  have hn₀ : 0 < n := by omega
  have hN : 0 < N := Nat.cast_pos.mpr hn₀
  have hN₂ : 2 ≤ N := by unfold N; exact_mod_cast hn
  let S := {M : UpperEntries n | ∀ i : Fin n, |ascendingGOEEigenvalue M i| ≤ 3}
  have hS : MeasurableSet S := by
    have he : S = ⋂ i : Fin n, {M : UpperEntries n | |ascendingGOEEigenvalue M i| ≤ 3} := by
      ext M
      simp only [S,mem_setOf_eq,mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (((continuous_apply i).comp (continuous_ascendingGOEEigenvalues n)).abs.measurable) measurable_const
  let _ : IsProbabilityMeasure (goe n) := goeProbability n
  have hTailS : (goe n).real Sᶜ ≤ N^(-(D+1)) := by
    have hSet : Sᶜ ⊆ {M : UpperEntries n | ∃ i : Fin n, 3 ≤ |ascendingGOEEigenvalue M i|} := by
      intro M hM
      by_contra hFails
      exact hM (fun i => (lt_of_not_ge fun h => hFails ⟨i,h⟩).le)
    refine (measureReal_mono hSet).trans ((measureReal_goe_any_eigenvalue_ge_three_le hn₀).trans ?_)
    rw [Real.rpow_neg hN.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hN _)]
    change N^(D+1)*Real.exp (-(7/300)*N) < 1/2 at hR
    linarith only [hR]
  refine ⟨B∩S,hB.inter hS,?_,?_⟩
  · rw [compl_inter]
    refine (measureReal_union_le Bᶜ Sᶜ).trans ((add_le_add hTail hTailS).trans ?_)
    rw [show -(D+1) = -D-1 by ring,Real.rpow_sub hN,Real.rpow_one]
    have hNx : 0 ≤ N^(-D) := Real.rpow_nonneg hN.le _
    have hLe := mul_le_mul_of_nonneg_right hN₂ hNx
    rw [← add_div,div_le_iff₀ hN]
    nlinarith only [hLe]
  · intro M hM i
    let v := ascendingGOEEigenvalue M
    have hv : Monotone v := fun a b h => sortedEigenvalue_antitone M (Fin.rev_le_rev.mpr h)
    have hReindex (s : Set ℝ) : coordinateCount s v = coordinateCount s (sortedEigenvalue M) :=
      coordinateCount_comp_equiv s (sortedEigenvalue M) Fin.revPerm
    let off : ℝ := if Even n then 1 else 1/2
    have hOff : off ∈ Icc (0 : ℝ) 1 := by dsimp only [off]; split <;> norm_num
    have hF : (∫ x in Iio (v i), semicircleDensity x) = semicircleCumulativeMass (v i) := by
      rw [semicircleCumulativeMass,integral_Iic_eq_integral_Iio]
    have hCount := hCounts M hM.1 (v i)
    dsimp only at hCount
    rw [hF,← hReindex,← hReindex] at hCount
    have hCDF := abs_cumulativeMass_sub_rank_le_of_dual_counts hn₀ hv i hOff hCount.1 hCount.2
    let j := (i : ℝ)-(((n-1)/2 : ℕ) : ℝ)
    have hRef : ((((n-1)/2 : ℕ) : ℝ)+off)/N = 1/2 := central_classical_rank_eq_one_half hn₀
    have hShift : ((i : ℝ)+off)/N = 1/2+j/N := by rw [← hRef]; unfold j; ring
    have hPower : N^ξ/N = N^(ξ-1) := by rw [Real.rpow_sub hN,Real.rpow_one]
    rw [hShift,hPower] at hCDF
    have hE : N^(ξ-1) < 1/(4*Real.pi) := by simpa only [Function.comp_def,neg_sub] using hSmall
    have hCap : |v i| ≤ 3 := hM.2 i
    have hBound := hEnvelope (Real.rpow_nonneg hN.le _) hE hCap hCDF
    simpa only [abs_div,abs_of_pos hN] using hBound

end LevyProbe
