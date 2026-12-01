module

public import Gaussian.GOEOperatorNormTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The global displacement estimate in LSY v4 (2.32). -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Matrix Rigidity
open scoped Matrix.Norms.L2Operator Topology

namespace LevyProbe

theorem abs_ascendingGOEEigenvalue_sub_le_sqrt_mul_opNorm {n : ℕ} (u w : UpperEntries n)
    {s : ℝ} (hs : 0 ≤ s) (i : Fin n) :
    |ascendingGOEEigenvalue (u+Real.sqrt s • w) i-ascendingGOEEigenvalue u i| ≤
      Real.sqrt s*‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill w)‖ := by
  let v := u+Real.sqrt s • w
  have h := abs_eigAsc_sub_le (symmetricFill_isHermitian v) (symmetricFill_isHermitian u) i
  change |ascendingGOEEigenvalue v i-ascendingGOEEigenvalue u i| ≤
    ‖symmetricFill v-symmetricFill u‖ at h
  have he : symmetricFill v-symmetricFill u = Real.sqrt s • symmetricFill w := by
    ext j k
    change u ⟨(min j k,max j k),min_le_max⟩ +
        Real.sqrt s*w ⟨(min j k,max j k),min_le_max⟩ -
        u ⟨(min j k,max j k),min_le_max⟩ =
      Real.sqrt s*w ⟨(min j k,max j k),min_le_max⟩
    ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg s),
    Matrix.l2_opNorm_def] at h
  exact h

/-- The perturbed ordered spectrum moves at most three square roots of
the variance time, with exponentially small failure probability. -/
theorem measureReal_gaussianFrom_weyl_displacement_ge_le {n : ℕ} (hn : 0 < n)
    (u : UpperEntries n) {s : ℝ} (hs : 0 < s) :
    (gaussianFrom u s).real {x | ∃ i : Fin n,
      3*Real.sqrt s ≤ |ascendingGOEEigenvalue x i-ascendingGOEEigenvalue u i|} ≤
      2*Real.exp (-(7/300)*(n : ℝ)) := by
  let G := fun w : UpperEntries n => u+Real.sqrt s • w
  let S := {x : UpperEntries n | ∃ i : Fin n,
    3*Real.sqrt s ≤ |ascendingGOEEigenvalue x i-ascendingGOEEigenvalue u i|}
  have hG : Measurable G := by unfold G; fun_prop
  have hSM : MeasurableSet S := by
    have he : S = ⋃ i : Fin n, {x : UpperEntries n |
      3*Real.sqrt s ≤ |ascendingGOEEigenvalue x i-ascendingGOEEigenvalue u i|} := by
      ext x
      simp only [S,mem_iUnion,mem_setOf_eq]
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    exact measurableSet_le measurable_const
      (((continuous_apply i).comp (continuous_ascendingGOEEigenvalues n)).sub
        continuous_const).abs.measurable
  change ((goe n).map G).real S ≤ _
  rw [map_measureReal_apply hG hSM]
  have hSub : G ⁻¹' S ⊆ {w : UpperEntries n | 3 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetricFill w)‖} := by
    rintro w ⟨i,hi⟩
    have h := hi.trans (abs_ascendingGOEEigenvalue_sub_le_sqrt_mul_opNorm u w hs.le i)
    rw [mul_comm (3 : ℝ)] at h
    exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.2 hs)).1 h
  have h := measureReal_goe_operatorNorm_ge_le hn (R := 3) le_rfl
  exact (measureReal_mono hSub).trans (h.trans_eq (by congr 2 <;> ring))

/-- The global displacement bound has arbitrary polynomial failure probability. -/
theorem eventually_gaussianFrom_weyl_displacement_arbitraryPowerTail {D : ℝ} (_hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) {s : ℝ}, 0 < s →
      (gaussianFrom u s).real {x | ∃ i : Fin n,
        3*Real.sqrt s ≤ |ascendingGOEEigenvalue x i-ascendingGOEEigenvalue u i|} ≤
        (n : ℝ)^(-D) := by
  have hPo := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero D (7/300) (by norm_num)
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLimit : Tendsto (fun n : ℕ => (n : ℝ)^D*Real.exp (-(7/300)*(n : ℝ))) atTop (𝓝 0) :=
    hPo.comp hCast
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLimit.eventually (Iio_mem_nhds (by norm_num : 0 < (1/2 : ℝ)))]
    with n hn hLimit
  intro u s hs
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (show 0 < n from hn)
  refine (measureReal_gaussianFrom_weyl_displacement_ge_le hn u hs).trans ?_
  rw [Real.rpow_neg hN.le,← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hN _)]
  linarith only [mem_Iio.mp hLimit]

/-- The normalized GOE spectrum lies in the interval from minus three
to three, with exponentially small failure probability. -/
theorem measureReal_goe_any_eigenvalue_ge_three_le {n : ℕ} (hn : 0 < n) :
    (goe n).real {x | ∃ i : Fin n, 3 ≤ |ascendingGOEEigenvalue x i|} ≤
      2*Real.exp (-(7/300)*(n : ℝ)) := by
  have hZero : ascendingGOEEigenvalue (0 : UpperEntries n) = fun _ => 0 := by
    have he : (0 : UpperEntries n) = diagonalEntries (fun _ => 0) := by
      funext q
      simp [diagonalEntries]
    rw [he]
    exact ascendingGOEEigenvalue_diagonalEntries (monotone_const)
  have hLaw : gaussianFrom (0 : UpperEntries n) 1 = goe n := by
    unfold gaussianFrom
    have he : (fun w : UpperEntries n => fun i => (0 : UpperEntries n) i+Real.sqrt 1*w i) = id := by
      funext w i
      simp
    rw [he,Measure.map_id]
  simpa only [hZero,Real.sqrt_one,mul_one,sub_zero,hLaw] using
    measureReal_gaussianFrom_weyl_displacement_ge_le hn (0 : UpperEntries n)
      (s := 1) zero_lt_one

end LevyProbe
