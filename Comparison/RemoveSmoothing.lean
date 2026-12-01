module

public import Comparison.WeightedPoisson
import Comparison.ExpectationBounds
import Gaussian.Subordination
import Reduction.SpectrumMeasurability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Removing Poisson smoothing under nearly microscopic resolvent control

Dominate the inverse-square profile of the test error by the spectral profile
of the resolvent at the coarser height. This provides the required estimate
for the whole eigenvalue sum, including eigenvalues outside the local window.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LevyProbe

private theorem poissonProfile_le_coarseProfile {c η : ℝ} (hη : 0 < η)
    (hscale : 1 ≤ c * η) (y : ℝ) :
    poissonProfile (c * y) ≤ η ^ 2 / (y ^ 2 + η ^ 2) := by
  have hsq : 1 ≤ (c * η) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hscale 2
  have hterm : y ^ 2 ≤ η ^ 2 * (c * y) ^ 2 := by
    calc
      y ^ 2 = 1 * y ^ 2 := (one_mul _).symm
      _ ≤ (c * η) ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = _ := by ring
  unfold poissonProfile
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `gtestimate`: the coarse normalized imaginary trace dominates the sum of
inverse-square profiles of the unfolded eigenvalues. -/
theorem sum_poissonProfile_le_traceResolvent_im {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    (E ρ : ℝ) {η : ℝ} (hη : 0 < η) (hscale : 1 ≤ (n : ℝ) * ρ * η) :
    (∑ j, poissonProfile ((n : ℝ) * ρ * (eigenvalue x j - E))) ≤
      (n : ℝ) * η * (traceResolvent x E η).im := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    _ ≤ ∑ j : Fin n, η ^ 2 / ((eigenvalue x j - E) ^ 2 + η ^ 2) :=
      Finset.sum_le_sum fun j _ => poissonProfile_le_coarseProfile hη hscale _
    _ = η * ∑ j : Fin n, η / ((eigenvalue x j - E) ^ 2 + η ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_div_assoc, ← pow_two]
    _ = _ := by rw [traceResolvent_im_eq_sum]; field_simp

private def spectralSum {n m : ℕ} (E ρ : ℝ) (F : (Fin m → ℝ) → ℝ) (x : UpperEntries n) : ℝ :=
  ∑ js : Fin m → Fin n, F (fun i => (n : ℝ) * ρ * (eigenvalue x (js i) - E))

private theorem spectralSum_integrable {n m : ℕ} (law : Measure (UpperEntries n))
    [IsFiniteMeasure law] (E ρ : ℝ) {F : (Fin m → ℝ) → ℝ} (hF : Measurable F)
    {A : ℝ} (hA : ∀ a, ‖F a‖ ≤ A) : Integrable (spectralSum E ρ F) law := by
  unfold spectralSum
  refine integrable_finsetSum _ (fun js _ => ?_)
  have hcoords : Measurable (fun x : UpperEntries n =>
      fun i : Fin m => (n : ℝ) * ρ * (eigenvalue x (js i) - E)) := by
    refine measurable_pi_iff.2 (fun i => ?_)
    exact ((measurable_eigenvalue (js i)).sub_const E).const_mul _
  exact (integrable_const A).mono' (hF.comp hcoords).aestronglyMeasurable
    (ae_of_all law fun x => hA _)

private theorem norm_spectralSum_error {n m : ℕ} (E ρ h C : ℝ)
    (F : (Fin m → ℝ) → ℝ)
    (herr : ∀ a, ‖poissonSmooth h F a - F a‖ ≤ C * Real.sqrt h * ∏ i, poissonProfile (a i))
    (x : UpperEntries n) :
    ‖spectralSum E ρ (poissonSmooth h F) x - spectralSum E ρ F x‖ ≤
      C * Real.sqrt h * (∑ j, poissonProfile ((n : ℝ) * ρ * (eigenvalue x j - E))) ^ m := by
  let y (j : Fin n) := poissonProfile ((n : ℝ) * ρ * (eigenvalue x j - E))
  unfold spectralSum
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun js _ => herr _)).trans ?_)
  change (∑ js : Fin m → Fin n, C * Real.sqrt h * ∏ i, y (js i)) ≤ _
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_i : Fin m) j => y j)]
  simp [y]

private def coarseBad {n : ℕ} (E η B : ℝ) : Set (UpperEntries n) :=
  {x | ∃ i, B < ‖diagonalResolvent x i E η‖}

private theorem measurableSet_coarseBad {n : ℕ} {E η B : ℝ} (hη : 0 < η) :
    MeasurableSet (coarseBad (n := n) E η B) := by
  rw [show coarseBad (n := n) E η B = ⋃ i : Fin n, {x | B < ‖diagonalResolvent x i E η‖} by
    ext x; simp [coarseBad]]
  refine MeasurableSet.iUnion fun i => ?_
  have hm : Measurable (fun x : UpperEntries n => ‖diagonalResolvent x i E η‖) :=
    (continuous_resolventEntry i i E η hη.ne').norm.measurable
  exact measurableSet_lt measurable_const hm

private theorem traceResolvent_im_le_of_notMem_coarseBad {n : ℕ} (hn : 0 < n)
    {E η B : ℝ} {x : UpperEntries n} (hx : x ∉ coarseBad E η B) :
    (traceResolvent x E η).im ≤ B := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiag (i : Fin n) : ‖diagonalResolvent x i E η‖ ≤ B :=
    le_of_not_gt (fun hi => hx ⟨i, hi⟩)
  calc
    _ ≤ ‖traceResolvent x E η‖ := Complex.im_le_norm _
    _ = ‖∑ i, diagonalResolvent x i E η‖ / (n : ℝ) := by
      rw [traceResolvent, norm_div, Complex.norm_natCast]
    _ ≤ (∑ i, ‖diagonalResolvent x i E η‖) / (n : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hn'.le
    _ ≤ (∑ _i : Fin n, B) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hdiag i) hn'.le
    _ = _ := by simp [nsmul_eq_mul, hn'.ne']

private theorem nat_mul_rpow_sub_one {n : ℕ} (hn : 0 < n) (s : ℝ) :
    (n : ℝ) * Real.rpow n (s - 1) = Real.rpow n s := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    _ = Real.rpow n 1 * Real.rpow n (s - 1) := by rw [show Real.rpow n 1 = (n : ℝ) from Real.rpow_one _]
    _ = Real.rpow n (1 + (s - 1)) := (Real.rpow_add hn' _ _).symm
    _ = _ := by congr 1; ring

private theorem smoothing_height_eq {n : ℕ} (hn : 0 < n) (ρ τ : ℝ) :
    (n : ℝ) * ρ * Real.rpow n (-1-τ) = ρ * Real.rpow n (-τ) := by
  rw [show -1-τ = -τ-1 by ring, mul_comm (n : ℝ) ρ, mul_assoc, nat_mul_rpow_sub_one hn]

private theorem sqrt_smoothing_height {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) (τ : ℝ) :
    Real.sqrt ((n : ℝ) * ρ * Real.rpow n (-1-τ)) =
      Real.sqrt ρ * Real.rpow n (-τ/2) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [smoothing_height_eq hn, Real.sqrt_mul hρ.le, Real.sqrt_eq_rpow (Real.rpow n (-τ)),
    ← show Real.rpow n (-τ * (1/2)) = (Real.rpow n (-τ)) ^ (1/2 : ℝ) from Real.rpow_mul hn'.le _ _]
  congr 2
  ring
private theorem norm_spectralSum_error_le_all {n m : ℕ} (E ρ : ℝ) {h C : ℝ} (hh₁ : h ≤ 1)
    (hC : 0 < C) (F : (Fin m → ℝ) → ℝ)
    (herr : ∀ a, ‖poissonSmooth h F a - F a‖ ≤ C * Real.sqrt h * ∏ i, poissonProfile (a i))
    (x : UpperEntries n) :
    ‖spectralSum E ρ (poissonSmooth h F) x - spectralSum E ρ F x‖ ≤ C * (n : ℝ) ^ m := by
  let y (j : Fin n) := poissonProfile ((n : ℝ) * ρ * (eigenvalue x j - E))
  have hy (j : Fin n) : 0 ≤ y j := (poissonProfile_pos _).le
  have hy₁ (j : Fin n) : y j ≤ 1 := poissonProfile_le_one _
  have hsum₀ : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun j _ => hy j
  have hsum : (∑ j, y j) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hy₁ j
      _ = _ := by simp
  have hsqrt : Real.sqrt h ≤ 1 := by simpa using Real.sqrt_le_sqrt hh₁
  calc
    _ ≤ C * Real.sqrt h * (∑ j, y j) ^ m := norm_spectralSum_error E ρ h C F herr x
    _ ≤ C * 1 * (n : ℝ) ^ m := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le)
        (pow_le_pow_left₀ hsum₀ hsum m) (pow_nonneg hsum₀ m) (by positivity)
    _ = _ := by rw [mul_one]

private theorem norm_spectralSum_error_le_coarse {n m : ℕ} (hn : 0 < n) (E ρ : ℝ) {h η C B : ℝ}
    (hη : 0 < η) (hC : 0 < C) (hscale : 1 ≤ (n : ℝ) * ρ * η)
    (F : (Fin m → ℝ) → ℝ)
    (herr : ∀ a, ‖poissonSmooth h F a - F a‖ ≤ C * Real.sqrt h * ∏ i, poissonProfile (a i))
    {x : UpperEntries n} (hx : x ∉ coarseBad E η B) :
    ‖spectralSum E ρ (poissonSmooth h F) x - spectralSum E ρ F x‖ ≤
      C * Real.sqrt h * ((n : ℝ) * η * B) ^ m := by
  refine (norm_spectralSum_error E ρ h C F herr x).trans ?_
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ m) (by positivity)
  · exact Finset.sum_nonneg fun _ _ => (poissonProfile_pos _).le
  · exact (sum_poissonProfile_le_traceResolvent_im hn x E ρ hη hscale).trans
      (mul_le_mul_of_nonneg_left (traceResolvent_im_le_of_notMem_coarseBad hn hx) (by positivity))

private theorem good_smoothing_rate {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ)
    (τ C : ℝ) :
    let σ := τ / (8 * (m : ℝ))
    C * Real.sqrt ((n : ℝ)*ρ*Real.rpow n (-1-τ)) *
      ((n : ℝ) * Real.rpow n (σ-1) * Real.rpow n σ) ^ m =
        (C * Real.sqrt ρ) * Real.rpow n (-(τ/4)) := by
  dsimp only
  let σ := τ / (8 * (m : ℝ))
  change C * Real.sqrt ((n : ℝ)*ρ*Real.rpow n (-1-τ)) *
    ((n : ℝ) * Real.rpow n (σ-1) * Real.rpow n σ) ^ m = _
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpower : -τ / 2 + (σ + σ) * (m : ℝ) = -(τ / 4) := by
    dsimp [σ]
    field_simp
    ring
  have hrpowadd (a b : ℝ) : Real.rpow n (a+b) = Real.rpow n a * Real.rpow n b :=
    Real.rpow_add hn' _ _
  have hrpowcount (a : ℝ) : Real.rpow n (a * (m : ℝ)) = (Real.rpow n a) ^ m :=
    Real.rpow_mul_natCast hn'.le _ _
  rw [sqrt_smoothing_height hn hρ, nat_mul_rpow_sub_one hn, ← hrpowadd, ← hrpowcount]
  calc
    _ = (C * Real.sqrt ρ) * (Real.rpow n (-τ / 2) * Real.rpow n ((σ + σ) * (m : ℝ))) := by ring
    _ = _ := by rw [← hrpowadd, hpower]

private theorem rpow_smoothing_tendsto_zero {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => Real.rpow n (-τ)) atTop (𝓝 (0 : ℝ)) :=
  (tendsto_rpow_neg_atTop hτ).comp tendsto_natCast_atTop_atTop

/-- `gtestimate`: comparison at height `n^(-1-τ)` transfers to the original tests. -/
theorem removePoissonSmoothing : RemovePoissonSmoothing := by
  classical
  intro laws lo hi E ρ τ m hlaws hE hρ hm hτ hτ₁ hnear F hF hFc
  let σ := τ / (8 * (m : ℝ))
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ < 1 := by
    dsimp [σ]
    apply (div_lt_iff₀ (by positivity)).2
    have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let D := (m : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨K, hK, n₀, hnearbound⟩ := hnear σ hσ hσ₁ σ D hσ hD
  obtain ⟨C, hC, herr⟩ := poissonSmooth_weighted_error hF hFc
  obtain ⟨A, hA⟩ := hFc.exists_bound_of_continuous hF.continuous
  have hsmallLim : Tendsto (fun n : ℕ => ρ * Real.rpow n (-τ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (rpow_smoothing_tendsto_zero hτ)
  have hsmall : ∀ᶠ n : ℕ in atTop, ρ * Real.rpow n (-τ) ≤ 1 :=
    (hsmallLim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn => le_of_lt hn
  have hσLim : Tendsto (fun n : ℕ => Real.rpow n σ) atTop atTop :=
    (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ ρ * Real.rpow n σ :=
    (hσLim.eventually (eventually_ge_atTop (1 / ρ))).mono fun _ hn => by
      simpa [mul_comm] using (div_le_iff₀ hρ).1 hn
  have hgoodLim : Tendsto (fun n : ℕ => (C * Real.sqrt ρ) * Real.rpow n (-(τ/4))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (rpow_smoothing_tendsto_zero (show 0 < τ/4 by positivity))
  have hbadLim : Tendsto (fun n : ℕ => (C * K) * Real.rpow n (-1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (rpow_smoothing_tendsto_zero (show (0 : ℝ) < 1 by norm_num))
  refine squeeze_zero_norm' (a := fun n : ℕ =>
    (C * Real.sqrt ρ) * Real.rpow n (-(τ/4)) + (C * K) * Real.rpow n (-1)) ?_ (by
      simpa using hgoodLim.add hbadLim)
  filter_upwards [eventually_ge_atTop (max 1 n₀), hsmall, hlarge] with n hn hsmallN hlargeN
  have hn₁ : 0 < n := (le_max_left 1 n₀).trans hn
  have hn₀ : n₀ ≤ n := (le_max_right 1 n₀).trans hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₁
  let η := Real.rpow n (σ-1)
  let h := (n : ℝ) * ρ * Real.rpow n (-1-τ)
  have hη : 0 < η := Real.rpow_pos_of_pos hn' _
  have hh : 0 < h := mul_pos (mul_pos hn' hρ) (Real.rpow_pos_of_pos hn' _)
  have hh₁ : h ≤ 1 := by simpa [h, smoothing_height_eq hn₁] using hsmallN
  have hscale : 1 ≤ (n : ℝ) * ρ * η := by
    change 1 ≤ (n : ℝ) * ρ * Real.rpow n (σ-1)
    rw [mul_comm (n : ℝ) ρ, mul_assoc, nat_mul_rpow_sub_one hn₁]
    exact hlargeN
  let μ := laws n
  let _ : IsProbabilityMeasure μ := hlaws n
  let bad := coarseBad (n := n) E η (Real.rpow n σ)
  have hbadMeas : MeasurableSet bad := measurableSet_coarseBad hη
  have hbad : (μ bad).toReal ≤ K * Real.rpow n (-D) := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans (hnearbound n hn₀ hn₁)
    rintro x ⟨i, hi⟩
    exact ⟨E, η, i, i, ⟨hE.1.le, hE.2.le⟩, hη, le_rfl, hi⟩
  have hFInt := spectralSum_integrable μ E ρ hF.continuous.measurable hA
  have hSmoothInt := spectralSum_integrable μ E ρ (measurable_poissonSmooth h hF.continuous.measurable)
    (norm_poissonSmooth_le hh hA)
  change ‖(∫ x, spectralSum E ρ (poissonSmooth h F) x ∂μ) -
      (∫ x, spectralSum E ρ F x ∂μ)‖ ≤ _
  rw [← integral_sub hSmoothInt hFInt]
  let B := (C * Real.sqrt ρ) * Real.rpow n (-(τ/4))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine (norm_integral_le_good_bad hbadMeas hB (fun x hx => ?_) (fun x =>
    norm_spectralSum_error_le_all E ρ hh₁ hC F (herr h hh hh₁) x)).trans ?_
  · exact (norm_spectralSum_error_le_coarse hn₁ E ρ hη hC hscale F (herr h hh hh₁) hx).trans_eq
      (good_smoothing_rate hn₁ hm hρ τ C)
  · change B + C * (n : ℝ) ^ m * (μ bad).toReal ≤ B + (C * K) * Real.rpow n (-1)
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ C * (n : ℝ) ^ m by positivity)).trans_eq ?_)
    calc
      C * (n : ℝ) ^ m * (K * Real.rpow n (-D)) =
          (C * K) * (Real.rpow n (m : ℝ) * Real.rpow n (-D)) := by
        rw [show Real.rpow n (m : ℝ) = (n : ℝ) ^ m from Real.rpow_natCast _ _]
        ring
      _ = (C * K) * Real.rpow n (-1) := by
        rw [← show Real.rpow n ((m : ℝ) + -D) = Real.rpow n (m : ℝ) * Real.rpow n (-D) from
          Real.rpow_add hn' _ _, show (m : ℝ) + -D = -1 by dsimp [D]; ring]

end LevyProbe
