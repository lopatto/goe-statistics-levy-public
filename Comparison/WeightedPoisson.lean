module

public import Reduction.Transfer
import Comparison.Poisson
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Cauchy

/-!
# Quantitative Poisson approximation for a compactly supported test

At distances at least r, compare the narrow Poisson kernel with the normalized
kernel of width r. Taking r = √h gives a uniform error of order √h.
Outside an enlarged support box, each distant coordinate instead contributes
an inverse-square factor with a prefactor of order h.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal

namespace LevyProbe

/-- The inverse-square profile used to dominate the smoothing error. -/
def poissonProfile (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

theorem poissonProfile_pos (x : ℝ) : 0 < poissonProfile x := by
  unfold poissonProfile
  positivity

theorem poissonProfile_le_one (x : ℝ) : poissonProfile x ≤ 1 := by
  unfold poissonProfile
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg x))

private theorem kernel_measurable (h : ℝ) : Measurable (poissonKernel h) := by
  unfold poissonKernel
  fun_prop

private theorem kernel_integral {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (∫ a, poissonKernel h (x - a)) = 1 := by
  let γ : ℝ≥0 := ⟨h, hh.le⟩
  have hγ : γ ≠ 0 := NNReal.coe_ne_zero.mp hh.ne'
  have heq (a : ℝ) : poissonKernel h (x - a) = cauchyPDFReal x γ a := by
    unfold poissonKernel cauchyPDFReal
    change h / (Real.pi * ((x - a) ^ 2 + h ^ 2)) =
      Real.pi⁻¹ * h * ((a - x) ^ 2 + h ^ 2)⁻¹
    rw [show (x - a) ^ 2 = (a - x) ^ 2 by ring]
    field_simp
  simp_rw [heq]
  exact integral_cauchyPDFReal_eq_one x hγ

private theorem kernel_integrable {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Integrable (fun a => poissonKernel h (x - a)) :=
  Integrable.of_integral_ne_zero (by rw [kernel_integral hh]; exact one_ne_zero)

private def kernelFamily {m : ℕ} (h x a : Fin m → ℝ) :=
  ∏ i, poissonKernel (h i) (x i - a i)

private theorem kernelFamily_nonneg {m : ℕ} {h : Fin m → ℝ} (hh : ∀ i, 0 < h i)
    (x a : Fin m → ℝ) : 0 ≤ kernelFamily h x a :=
  Finset.prod_nonneg (fun i _ => poissonKernel_nonneg (hh i).le _)

private theorem kernelFamily_integral {m : ℕ} {h : Fin m → ℝ} (hh : ∀ i, 0 < h i)
    (x : Fin m → ℝ) : (∫ a, kernelFamily h x a) = 1 := by
  unfold kernelFamily
  rw [integral_fin_nat_prod_volume_eq_prod (fun i a => poissonKernel (h i) (x i - a))]
  simp_rw [kernel_integral (hh _)]
  simp

private theorem kernelFamily_integrable {m : ℕ} {h : Fin m → ℝ} (hh : ∀ i, 0 < h i)
    (x : Fin m → ℝ) : Integrable (kernelFamily h x) :=
  Integrable.of_integral_ne_zero (by rw [kernelFamily_integral hh]; exact one_ne_zero)

private theorem integrable_mul_of_norm_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F p : α → ℝ} (hF : Measurable F) {A : ℝ} (hA : ∀ a, ‖F a‖ ≤ A)
    (hp : Integrable p μ) (hp₀ : ∀ a, 0 ≤ p a) : Integrable (fun a => F a * p a) μ := by
  refine (hp.const_mul A).mono' (hF.aestronglyMeasurable.mul hp.aestronglyMeasurable)
    (ae_of_all _ fun a => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hp₀ a)]
  exact mul_le_mul_of_nonneg_right (hA a) (hp₀ a)

/-- The Poisson smoothed test is measurable in the unfolded spectral coordinates. -/
theorem measurable_poissonSmooth {m : ℕ} (h : ℝ) {F : (Fin m → ℝ) → ℝ}
    (hF : Measurable F) : Measurable (poissonSmooth h F) := by
  unfold poissonSmooth
  have hprod : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      ∏ i, poissonKernel h (p.1 i - p.2 i)) := by
    refine Finset.measurable_prod Finset.univ fun i _ => (kernel_measurable h).comp ?_
    exact ((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd)
  exact ((hF.comp measurable_snd).mul hprod).stronglyMeasurable.integral_prod_right'.measurable

/-- The Poisson smoothed test has the same uniform bound as the original test. -/
theorem norm_poissonSmooth_le {m : ℕ} {h : ℝ} (hh : 0 < h) {F : (Fin m → ℝ) → ℝ}
    {A : ℝ} (hA : ∀ a, ‖F a‖ ≤ A) (x : Fin m → ℝ) : ‖poissonSmooth h F x‖ ≤ A := by
  let p := kernelFamily (fun _ : Fin m => h) x
  have hp : Integrable p := kernelFamily_integrable (fun _ => hh) x
  have hp₀ : ∀ a, 0 ≤ p a := kernelFamily_nonneg (fun _ => hh) x
  have hp₁ : (∫ a, p a) = 1 := kernelFamily_integral (fun _ => hh) x
  change ‖∫ a, F a * p a‖ ≤ A
  calc
    ‖∫ a, F a * p a‖ ≤ ∫ a, A * p a := by
      refine norm_integral_le_of_norm_le (hp.const_mul A) (ae_of_all _ fun a => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hp₀ a)]
      exact mul_le_mul_of_nonneg_right (hA a) (hp₀ a)
    _ = A := by rw [integral_const_mul, hp₁, mul_one]

private theorem kernel_compare_at_distance {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    {z : ℝ} (hz : r ≤ |z|) : poissonKernel h z ≤ (2 * h / r) * poissonKernel r z := by
  have hsq : r ^ 2 ≤ z ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ hr.le hz 2
  have hden : z ^ 2 + r ^ 2 ≤ 2 * (z ^ 2 + h ^ 2) := by linarith [sq_nonneg h]
  calc
    poissonKernel h z = (2 * h) / (Real.pi * (2 * (z ^ 2 + h ^ 2))) := by
      unfold poissonKernel
      rw [← mul_assoc, mul_comm Real.pi 2, mul_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ ≤ (2 * h) / (Real.pi * (z ^ 2 + r ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hden Real.pi_pos.le)
    _ = (2 * h / r) * poissonKernel r z := by
      unfold poissonKernel
      field_simp

private theorem kernelFamily_compare_at_distance {m : ℕ} {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (x a : Fin m → ℝ) (i : Fin m) (hi : r ≤ |x i - a i|) :
    kernelFamily (fun _ => h) x a ≤
      (2 * h / r) * kernelFamily (fun j => if j = i then r else h) x a := by
  unfold kernelFamily
  calc
    _ ≤ ∏ j, (if j = i then 2 * h / r else 1) *
        poissonKernel (if j = i then r else h) (x j - a j) := by
      refine Finset.prod_le_prod₀ (fun _ _ => poissonKernel_nonneg hh.le _) (fun j _ => ?_)
      by_cases hj : j = i
      · subst j
        simpa using kernel_compare_at_distance hh hr hi
      · simp [hj]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

private theorem pointwise_kernel_error {m : ℕ} {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} (hK : LipschitzWith K F)
    {A : ℝ} (hA : ∀ a, ‖F a‖ ≤ A) (x a : Fin m → ℝ) :
    ‖(F a - F x) * kernelFamily (fun _ => h) x a‖ ≤
      ((K : ℝ) * r) * kernelFamily (fun _ => h) x a +
      (4 * A * (h / r)) * ∑ i, kernelFamily (fun j => if j = i then r else h) x a := by
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA x)
  have hbase := kernelFamily_nonneg (fun _ => hh) x a
  have hcoarse (i : Fin m) : 0 ≤ kernelFamily (fun j => if j = i then r else h) x a :=
    kernelFamily_nonneg (fun j => by split_ifs <;> assumption) x a
  rw [norm_mul, Real.norm_of_nonneg hbase]
  by_cases hnear : ‖a - x‖ ≤ r
  · refine (mul_le_mul_of_nonneg_right ?_ hbase).trans (le_add_of_nonneg_right ?_)
    · exact (hK.norm_sub_le a x).trans (mul_le_mul_of_nonneg_left hnear K.coe_nonneg)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hcoarse i)
  · obtain ⟨i, hi⟩ : ∃ i, r < |x i - a i| := by
      by_contra! habs
      exact hnear ((pi_norm_le_iff_of_nonneg hr.le).2 fun i => by
        simpa [Real.norm_eq_abs, abs_sub_comm] using habs i)
    have htail := kernelFamily_compare_at_distance hh hr x a i hi.le
    have hdiff : ‖F a - F x‖ ≤ 2 * A := by
      linarith [(norm_sub_le (F a) (F x)), hA a, hA x]
    calc
      _ ≤ (2 * A) * kernelFamily (fun _ => h) x a := mul_le_mul_of_nonneg_right hdiff hbase
      _ ≤ (2 * A) * ((2 * h / r) * kernelFamily (fun j => if j = i then r else h) x a) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (4 * A * (h / r)) * kernelFamily (fun j => if j = i then r else h) x a := by ring
      _ ≤ (4 * A * (h / r)) * ∑ i, kernelFamily (fun j => if j = i then r else h) x a :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hcoarse j) (Finset.mem_univ i))
          (by positivity)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) hbase)

private theorem norm_poissonSmooth_sub_le {m : ℕ} {h : ℝ} (hh : 0 < h)
    {F : (Fin m → ℝ) → ℝ} (hF : Measurable F) {K : ℝ≥0} (hK : LipschitzWith K F)
    {A : ℝ} (hA : ∀ a, ‖F a‖ ≤ A) (x : Fin m → ℝ) :
    ‖poissonSmooth h F x - F x‖ ≤ ((K : ℝ) + 4 * A * m) * Real.sqrt h := by
  classical
  let r := Real.sqrt h
  have hr : 0 < r := Real.sqrt_pos.2 hh
  let p := kernelFamily (fun _ : Fin m => h) x
  let q (i : Fin m) := kernelFamily (fun j => if j = i then r else h) x
  have hp : Integrable p := kernelFamily_integrable (fun _ => hh) x
  have hp₀ : ∀ a, 0 ≤ p a := kernelFamily_nonneg (fun _ => hh) x
  have hp₁ : (∫ a, p a) = 1 := kernelFamily_integral (fun _ => hh) x
  have hscale (i j : Fin m) : 0 < (if j = i then r else h) := by split_ifs <;> assumption
  have hq (i : Fin m) : Integrable (q i) := kernelFamily_integrable (hscale i) x
  have hq₁ (i : Fin m) : (∫ a, q i a) = 1 := kernelFamily_integral (hscale i) x
  have hqsum : Integrable (fun a => ∑ i, q i a) := integrable_finsetSum _ (fun i _ => hq i)
  have hdiff : poissonSmooth h F x - F x = ∫ a, (F a - F x) * p a := by
    simp_rw [sub_mul]
    rw [integral_sub (integrable_mul_of_norm_bounded hF hA hp hp₀) (hp.const_mul (F x)),
      integral_const_mul, hp₁, mul_one]
    rfl
  have hint₁ := hp.const_mul ((K : ℝ) * r)
  have hint₂ := hqsum.const_mul (4 * A * (h / r))
  have hdiv : h / r = r := by
    rw [div_eq_iff hr.ne', ← sq]
    exact (Real.sq_sqrt hh.le).symm
  rw [hdiff]
  calc
    _ ≤ ∫ a, ((K : ℝ) * r) * p a + (4 * A * (h / r)) * ∑ i, q i a :=
      norm_integral_le_of_norm_le (hint₁.add hint₂) (ae_of_all _ fun a =>
        pointwise_kernel_error hh hr hK hA x a)
    _ = _ := by
      rw [integral_add hint₁ hint₂, integral_const_mul, integral_const_mul, hp₁, mul_one,
        integral_finsetSum _ (fun i _ => hq i), hdiv]
      simp_rw [hq₁]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      dsimp [r]
      ring

private def windowMass (h L x : ℝ) : ℝ := ∫ a in Icc (-L) L, poissonKernel h (x - a)

private theorem windowMass_nonneg {h : ℝ} (hh : 0 < h) (L x : ℝ) :
    0 ≤ windowMass h L x := integral_nonneg fun _ => poissonKernel_nonneg hh.le _

private theorem windowMass_le_one {h : ℝ} (hh : 0 < h) (L x : ℝ) :
    windowMass h L x ≤ 1 := by
  unfold windowMass
  rw [← kernel_integral hh x]
  exact setIntegral_le_integral (kernel_integrable hh x)
    (ae_of_all _ fun _ => poissonKernel_nonneg hh.le _)

private theorem one_le_mul_poissonProfile {L x : ℝ} (hx : |x| ≤ L + 1) :
    1 ≤ (1 + (L + 1) ^ 2) * poissonProfile x := by
  have hs : x ^ 2 ≤ (L + 1) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  unfold poissonProfile
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  linarith

private theorem kernel_le_profile_outside {h L x a : ℝ} (hh : 0 < h) (hL : 0 < L)
    (hx : L + 1 < |x|) (ha : |a| ≤ L) :
    poissonKernel h (x - a) ≤ (h * (1 + (L + 1) ^ 2) / Real.pi) * poissonProfile x := by
  have htri : |x| ≤ |x - a| + |a| := by
    simpa only [sub_add_cancel] using abs_add_le (x - a) a
  have hdist : 1 ≤ |x - a| := by linarith
  have hres : |x| ≤ (L + 1) * |x - a| := by
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hdist)]
  have hdist₂ : 1 ≤ (x - a) ^ 2 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hdist 2
  have hres₂ : x ^ 2 ≤ (L + 1) ^ 2 * (x - a) ^ 2 := by
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hres 2
  have hQ : 0 ≤ 1 + (L + 1) ^ 2 := by positivity
  have hbound : 1 + x ^ 2 ≤ (1 + (L + 1) ^ 2) * ((x - a) ^ 2 + h ^ 2) := by
    calc
      _ ≤ (x - a) ^ 2 + (L + 1) ^ 2 * (x - a) ^ 2 := add_le_add hdist₂ hres₂
      _ = (1 + (L + 1) ^ 2) * (x - a) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hQ
  unfold poissonKernel poissonProfile
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ h * ((1 + (L + 1) ^ 2) * ((x - a) ^ 2 + h ^ 2)) := mul_le_mul_of_nonneg_left hbound hh.le
    _ = _ := by field_simp

private theorem windowMass_le_profile_outside {h L x : ℝ} (hh : 0 < h) (hL : 0 < L)
    (hx : L + 1 < |x|) :
    windowMass h L x ≤ h * (2 * L * (1 + (L + 1) ^ 2) / Real.pi) * poissonProfile x := by
  let C := (h * (1 + (L + 1) ^ 2) / Real.pi) * poissonProfile x
  have hfinite : (volume : Measure ℝ) (Icc (-L) L) ≠ ⊤ := by rw [Real.volume_Icc]; simp
  unfold windowMass
  calc
    (∫ a in Icc (-L) L, poissonKernel h (x - a)) ≤ ∫ _a in Icc (-L) L, C := by
      refine setIntegral_mono_on (kernel_integrable hh x).integrableOn (integrableOn_const hfinite)
        measurableSet_Icc fun a ha => ?_
      exact kernel_le_profile_outside hh hL hx (abs_le.mpr ha)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      dsimp [C]
      ring

private theorem norm_poissonSmooth_le_windowMass {m : ℕ} {h L : ℝ} (hh : 0 < h)
    {F : (Fin m → ℝ) → ℝ} {A : ℝ} (hA : ∀ a, ‖F a‖ ≤ A)
    (hbox : ∀ a, F a ≠ 0 → ∀ i, |a i| ≤ L) (x : Fin m → ℝ) :
    ‖poissonSmooth h F x‖ ≤ A * ∏ i, windowMass h L (x i) := by
  let f (i : Fin m) := (Icc (-L) L).indicator (fun a => poissonKernel h (x i - a))
  let p (a : Fin m → ℝ) := ∏ i, f i (a i)
  have hfactor (i : Fin m) (a : ℝ) : 0 ≤ f i a ∧ f i a ≤ poissonKernel h (x i - a) := by
    by_cases ha : a ∈ Icc (-L) L <;> simp [f, ha, poissonKernel_nonneg hh.le]
  have hnonneg (a : Fin m → ℝ) : 0 ≤ p a := Finset.prod_nonneg (fun i _ => (hfactor i _).1)
  have hpm : Measurable p := by
    unfold p
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    have hf : Measurable (f i) := ((kernel_measurable h).comp
      (measurable_id.const_sub (x i))).indicator measurableSet_Icc
    exact hf.comp (measurable_pi_apply i)
  have hp : Integrable p := by
    refine (kernelFamily_integrable (fun _ => hh) x).mono' hpm.aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (hnonneg a)]
    exact Finset.prod_le_prod₀ (fun i _ => (hfactor i _).1) (fun i _ => (hfactor i _).2)
  change ‖∫ a, F a * kernelFamily (fun _ => h) x a‖ ≤ _
  calc
    _ ≤ ∫ a, A * p a := by
      refine norm_integral_le_of_norm_le (hp.const_mul A) (ae_of_all _ fun a => ?_)
      have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA a)
      by_cases ha : F a = 0
      · simp [ha, mul_nonneg hA₀ (hnonneg a)]
      · have heq : p a = kernelFamily (fun _ => h) x a := by
          unfold p kernelFamily
          refine Finset.prod_congr rfl fun i _ => ?_
          exact indicator_of_mem (abs_le.mp (hbox a ha i)) _
        rw [heq, norm_mul, Real.norm_of_nonneg (kernelFamily_nonneg (fun _ => hh) x a)]
        exact mul_le_mul_of_nonneg_right (hA a) (kernelFamily_nonneg (fun _ => hh) x a)
    _ = _ := by
      rw [integral_const_mul]
      unfold p
      rw [integral_fin_nat_prod_volume_eq_prod f]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      exact integral_indicator measurableSet_Icc

/-- `gtestimate`: smoothed minus original test is dominated by a product of
integrable inverse-square profiles, with a coefficient tending to zero. -/
theorem poissonSmooth_weighted_error {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x,
      ‖poissonSmooth h F x - F x‖ ≤ C * Real.sqrt h * ∏ i, poissonProfile (x i) := by
  classical
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hFc hF (by simp)
  obtain ⟨A, hA⟩ := hFc.exists_bound_of_continuous hF.continuous
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  obtain ⟨L, hL, hLbound⟩ := hFc.isCompact.isBounded.exists_pos_norm_le
  have hbox (a : Fin m → ℝ) (ha : F a ≠ 0) (i : Fin m) : |a i| ≤ L := by
    have has : a ∈ tsupport F := by
      by_contra hn
      exact ha (image_eq_zero_of_notMem_tsupport hn)
    exact (norm_le_pi_norm a i).trans (hLbound a has)
  let B := 1 + (L + 1) ^ 2
  let W := max B (2 * L * B / Real.pi)
  let U := (K : ℝ) + 4 * A * m
  have hB : 0 < B := by unfold B; positivity
  have hW : 0 < W := hB.trans_le (le_max_left _ _)
  have hU : 0 ≤ U := by unfold U; positivity
  let C := U * B ^ m + A * W ^ m + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun h hh hh₁ x => ?_⟩
  have hq₀ : 0 ≤ ∏ i, poissonProfile (x i) :=
    Finset.prod_nonneg (fun i _ => (poissonProfile_pos _).le)
  by_cases hx : ∀ i, |x i| ≤ L + 1
  · have hnear : 1 ≤ B ^ m * ∏ i, poissonProfile (x i) := by
      rw [show B ^ m = ∏ _i : Fin m, B by simp, ← Finset.prod_mul_distrib]
      simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin m)))
        (f := fun _ => (1 : ℝ)) (g := fun i => B * poissonProfile (x i))
        (fun _ _ => zero_le_one) (fun i _ => one_le_mul_poissonProfile (hx i))
    calc
      _ ≤ U * Real.sqrt h := norm_poissonSmooth_sub_le hh hF.continuous.measurable hK hA x
      _ ≤ (U * Real.sqrt h) * (B ^ m * ∏ i, poissonProfile (x i)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hnear (by positivity : 0 ≤ U * Real.sqrt h)
      _ = (U * B ^ m) * Real.sqrt h * ∏ i, poissonProfile (x i) := by ring
      _ ≤ _ := by
        have hUC : U * B ^ m ≤ C := by dsimp [C]; linarith [mul_nonneg hA₀ (pow_nonneg hW.le m)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUC (Real.sqrt_nonneg _)) hq₀
  · obtain ⟨i, hi⟩ : ∃ i, L + 1 < |x i| := by
      simpa only [not_forall, not_le] using hx
    have hzero : F x = 0 := by
      by_contra hn
      linarith [hbox x hn i]
    have htail (j : Fin m) (hj : L + 1 < |x j|) :
        windowMass h L (x j) ≤ h * (W * poissonProfile (x j)) := by
      refine (windowMass_le_profile_outside hh hL hj).trans ?_
      have hBW : 2 * L * B / Real.pi ≤ W := le_max_right _ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBW hh.le) (poissonProfile_pos _).le
    have hall (j : Fin m) : windowMass h L (x j) ≤ W * poissonProfile (x j) := by
      by_cases hj : |x j| ≤ L + 1
      · exact (windowMass_le_one hh L _).trans ((one_le_mul_poissonProfile hj).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (poissonProfile_pos _).le))
      · exact (htail j (lt_of_not_ge hj)).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hh₁
            (mul_nonneg hW.le (poissonProfile_pos _).le))
    have hprod : (∏ j, windowMass h L (x j)) ≤ h * (W ^ m * ∏ j, poissonProfile (x j)) := by
      calc
        _ ≤ ∏ j, (if j = i then h else 1) * (W * poissonProfile (x j)) := by
          refine Finset.prod_le_prod₀ (fun j _ => windowMass_nonneg hh L (x j)) (fun j _ => ?_)
          by_cases hj : j = i
          · subst j
            simpa using htail i hi
          · simpa [hj] using hall j
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          simp
    have hhr : h ≤ Real.sqrt h := by
      have hs : Real.sqrt h ≤ 1 := by simpa using Real.sqrt_le_sqrt hh₁
      nlinarith [Real.sq_sqrt hh.le, mul_nonneg (Real.sqrt_nonneg h) (sub_nonneg.mpr hs)]
    rw [hzero, sub_zero]
    calc
      _ ≤ A * ∏ j, windowMass h L (x j) := norm_poissonSmooth_le_windowMass hh hA hbox x
      _ ≤ A * (h * (W ^ m * ∏ j, poissonProfile (x j))) := mul_le_mul_of_nonneg_left hprod hA₀
      _ = (A * W ^ m) * h * ∏ j, poissonProfile (x j) := by ring
      _ ≤ _ := by
        have hAC : A * W ^ m ≤ C := by dsimp [C]; linarith [mul_nonneg hU (pow_nonneg hB.le m)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hAC hhr hh.le hC.le) hq₀

end LevyProbe
