module

public import Gaussian.GOEStart
import Comparison.GaussianCutoffTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial spectral bounds under the actual deformed GOE law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

/-- The eigenvalues of the reflected real matrix are bounded by its
Euclidean operator norm. -/
theorem abs_eigenvalue_le_symmetricFill_opNorm {n : ℕ}
    (x : UpperEntries n) (i : Fin n) :
    |eigenvalue x i| ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖ := by
  let hA := symmetricFill_isHermitian x
  let b := hA.eigenvectorBasis
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)
  have hEig : T (b i) = eigenvalue x i • b i := by
    apply WithLp.ofLp_injective 2
    simpa only [T,b,Matrix.ofLp_toEuclideanCLM,WithLp.ofLp_smul,eigenvalue] using
      hA.mulVec_eigenvectorBasis i
  have h := T.le_opNorm (b i)
  rw [hEig,norm_smul,b.orthonormal.norm_eq_one,mul_one,mul_one,Real.norm_eq_abs] at h
  exact h

private theorem eventually_exp_neg_pow_le_nat_rpow {c : ℝ} (hc : 0 < c) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-c*(n : ℝ)^c) ≤ (n : ℝ)^(-q) := by
  have hScale : Tendsto (fun n : ℕ => (n : ℝ)^c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  have hsmall := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q/c) c hc).comp hScale
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^q*Real.exp (-c*(n : ℝ)^c)) atTop (𝓝 0) := by
    refine hsmall.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [Function.comp_apply, ← Real.rpow_mul hN.le,
      show c*(q/c)=q by field_simp]
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn h
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hN.le,← one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hN _)).2 (by simpa only [mul_comm] using h.le)

/-- A polynomial operator norm cap for the actual Gaussian ensemble,
uniform over the deterministic start. -/
theorem eventually_gaussianFrom_opNorm_le_add_square_powerTail (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) {s : ℝ}, 0 ≤ s → s ≤ 1 →
      (gaussianFrom u s).real {x |
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill u)‖+(n : ℝ)^2 <
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill x)‖} ≤ (n : ℝ)^(-q) := by
  obtain ⟨c,hc,hCut⟩ :=
    eventually_goe_gaussianCutoffBad_stretched_exp (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hCut,
    eventually_exp_neg_pow_le_nat_rpow hc q] with n hn hCut hTail
  intro u s hs hs₁
  let f := fun w : UpperEntries n => fun k => u k+Real.sqrt s*w k
  let A := fun y : UpperEntries n =>
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (symmetricFill y)
  have hf : Measurable f := Measurable.of_eval fun _ => by fun_prop
  have hA : Continuous (fun y => ‖A y‖) := continuous_symmetricFill_opNorm n
  have hMeas : MeasurableSet {x : UpperEntries n | ‖A u‖+(n : ℝ)^2 < ‖A x‖} :=
    measurableSet_lt measurable_const hA.measurable
  change ((goe n).map f).real {x | ‖A u‖+(n : ℝ)^2 < ‖A x‖} ≤ _
  rw [map_measureReal_apply hf hMeas]
  refine (measureReal_mono ?_).trans (hCut.le.trans hTail)
  intro w hw
  change ‖A u‖+(n : ℝ)^2 < ‖A (f w)‖ at hw
  by_contra hbad
  have hw' (k : UpperIndex n) : |w k| ≤ 1 := by
    apply le_of_not_gt
    intro h
    exact hbad ⟨k, by simpa only [neg_zero,Real.rpow_zero] using h⟩
  have hNorm := norm_symmetricFill_le_of_entryBound hn w zero_le_one hw'
  have hEq : A (f w) = A u+Real.sqrt s • A w := by
    have he : symmetricFill (f w) = symmetricFill u+Real.sqrt s • symmetricFill w := by
      ext i j
      rfl
    unfold A
    rw [he,map_add,map_smul]
  have hS : Real.sqrt s ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs₁
  have h : ‖A (f w)‖ ≤ ‖A u‖+(n : ℝ)^2 := by
    rw [hEq]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [one_mul,mul_one] using mul_le_mul hS hNorm (norm_nonneg _) zero_le_one
  exact (not_lt_of_ge h) hw

end LevyProbe
