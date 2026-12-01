module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A fractional power detects the nonzero imaginary part of an input in the
closed right half-plane. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Real Topology

namespace LevyProbe

/-- A nonreal input strictly increases the real fractional power above the
fractional power of its real part. -/
theorem re_rpow_lt_re_cpow_of_im_ne_zero {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    {z : ℂ} (hz : 0 ≤ z.re) (him : z.im ≠ 0) : z.re^β < (z^(β:ℂ)).re := by
  have hArg := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hz)
  have hZero : (0:ℝ) ∈ Icc (-(π/2)) (π/2) := by
    constructor <;> linarith [Real.pi_pos]
  have hNe : 0 ≠ z.arg := by
    intro h
    exact him ((Complex.arg_eq_zero_iff.mp h.symm).2)
  have hCos : 0 ≤ Real.cos z.arg := Real.cos_nonneg_of_mem_Icc hArg
  have hPow := rpow_one_add_le_one_add_mul_self
    (s := Real.cos z.arg - 1) (by linarith) hβ.le hβ₁.le
  rw [show 1+(Real.cos z.arg-1) = Real.cos z.arg by ring] at hPow
  have hConc := strictConcaveOn_cos_Icc.2 hZero hArg hNe
    (sub_pos.mpr hβ₁) hβ (sub_add_cancel 1 β)
  change (1-β)*Real.cos 0 + β*Real.cos z.arg < Real.cos ((1-β)*0+β*z.arg) at hConc
  rw [Real.cos_zero,mul_one,mul_zero,zero_add,mul_comm β z.arg] at hConc
  have hStrict : Real.cos z.arg ^ β < Real.cos (z.arg*β) := by
    apply hPow.trans_lt
    convert hConc using 1
    ring
  have hzNe : z ≠ 0 := fun h => him (by simp [h])
  rw [Complex.cpow_ofReal_re, ← Complex.norm_mul_cos_arg, Real.mul_rpow (norm_nonneg _) hCos]
  exact mul_lt_mul_of_pos_left hStrict (Real.rpow_pos_of_pos (norm_pos_iff.mpr hzNe) β)

/-- The corresponding weak inequality also holds on the real axis. -/
theorem re_rpow_le_re_cpow {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    {z : ℂ} (hz : 0 ≤ z.re) : z.re^β ≤ (z^(β:ℂ)).re := by
  by_cases him : z.im = 0
  · have h : (z.re:ℂ) = z := Complex.ext rfl (by simpa using him.symm)
    apply le_of_eq
    calc
      z.re^β = (((z.re:ℝ)^β:ℝ):ℂ).re := by simp
      _ = (z^(β:ℂ)).re := by rw [Complex.ofReal_cpow hz,h]
  · exact (re_rpow_lt_re_cpow_of_im_ne_zero hβ hβ₁ hz him).le

/-- On a right half disk, a fixed nonzero imaginary part produces a uniform
positive gap in the real fractional-power inequality. -/
theorem exists_re_cpow_sub_lower_bound {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ z : ℂ, ‖z‖ ≤ B → 0 ≤ z.re → ε ≤ |z.im| →
      c ≤ (z^(β:ℂ)).re - z.re^β := by
  let K : Set ℂ := closedBall 0 B ∩ ({z | 0 ≤ z.re} ∩ {z | ε ≤ |z.im|})
  have hK : IsCompact K :=
    (isCompact_closedBall (0:ℂ) B).inter_right
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_const Complex.continuous_im.abs))
  let F : ℂ → ℝ := fun z => (z^(β:ℂ)).re - z.re^β
  have hPos (z : ℂ) (hz : z ∈ K) : 0 < F z := by
    apply sub_pos.mpr
    refine re_rpow_lt_re_cpow_of_im_ne_zero hβ hβ₁ hz.2.1 ?_
    intro hi
    have h := hz.2.2
    simp only [mem_ofPred_eq,hi,abs_zero] at h
    exact hε.not_ge h
  have hCont : ContinuousOn F K := by
    intro z hz
    have hPow : ContinuousAt (fun w : ℂ => w^(β:ℂ)) z :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz.2.1) (by simpa using hβ)
    exact ((Complex.continuous_re.continuousAt.comp hPow).sub
      ((Real.continuous_rpow_const hβ.le).continuousAt.comp
        Complex.continuous_re.continuousAt)).continuousWithinAt
  have hMem (z : ℂ) (hnorm : ‖z‖ ≤ B) (hre : 0 ≤ z.re)
      (him : ε ≤ |z.im|) : z ∈ K := ⟨by simpa [mem_closedBall,dist_zero_right],hre,him⟩
  by_cases hNE : K.Nonempty
  · obtain ⟨w, hw, hMin⟩ := hK.exists_isMinOn hNE hCont
    exact ⟨F w, hPos w hw, fun z hn hre him =>
      isMinOn_iff.mp hMin z (hMem z hn hre him)⟩
  · exact ⟨1, zero_lt_one, fun z hn hre him => (hNE ⟨z,hMem z hn hre him⟩).elim⟩

/-- The real moment gap controls the probability of a nontrivial imaginary part
uniformly over all distributions supported in the right half disk. -/
theorem exists_measureReal_im_tail_le_fractional_gap {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (X : Ω → ℂ), (∀ x, ‖X x‖ ≤ B) → (∀ x, 0 ≤ (X x).re) →
      let F := fun x => ((X x)^(β:ℂ)).re - (X x).re^β
      Integrable F μ → μ.real {x | ε ≤ |(X x).im|} ≤ C * ∫ x, F x ∂μ := by
  obtain ⟨c, hc, hgap⟩ := exists_re_cpow_sub_lower_bound hβ hβ₁ B hε
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro Ω _ μ _ X hNorm hRe F hInt
  have hPos : 0 ≤ᵐ[μ] F := Filter.Eventually.of_forall fun x =>
    sub_nonneg.mpr (re_rpow_le_re_cpow hβ hβ₁ (hRe x))
  have hSub : {x | ε ≤ |(X x).im|} ⊆ {x | c ≤ F x} :=
    fun x hx => hgap (X x) (hNorm x) (hRe x) hx
  calc
    μ.real {x | ε ≤ |(X x).im|} ≤ μ.real {x | c ≤ F x} := measureReal_mono hSub
    _ ≤ (∫ x, F x ∂μ) / c := by
      apply (le_div_iff₀ hc).2
      simpa [mul_comm] using mul_meas_ge_le_integral_of_nonneg hPos hInt c
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

/-- For variables in a fixed right half disk, a small fractional-power gap
forces a small absolute moment of the imaginary part. -/
theorem exists_integral_abs_im_rpow_le_fractional_gap {β s : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℂ), Measurable X → (∀ x, ‖X x‖ ≤ B) → (∀ x, 0 ≤ (X x).re) →
      let F := fun x => ((X x)^(β:ℂ)).re - (X x).re^β
      Integrable F μ → (∫ x, |(X x).im|^s ∂μ) ≤ ε^s + C * ∫ x, F x ∂μ := by
  obtain ⟨C, hC, hTail⟩ := exists_measureReal_im_tail_le_fractional_gap hβ hβ₁ B hε
  refine ⟨B^s*C, mul_nonneg (Real.rpow_nonneg hB s) hC.le, ?_⟩
  intro Ω _ μ _ X hX hNorm hRe F hInt
  let A : Set Ω := {x | ε ≤ |(X x).im|}
  have hMeas := (continuous_abs.comp Complex.continuous_im).measurable.comp hX
  have hA : MeasurableSet A := measurableSet_le measurable_const hMeas
  let M : Ω → ℝ := fun x => |(X x).im|^s
  have hMB (x : Ω) : M x ≤ B^s :=
    Real.rpow_le_rpow (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (hNorm x)) hs.le
  have hMnonneg (x : Ω) : 0 ≤ M x := Real.rpow_nonneg (abs_nonneg _) _
  have hMI : Integrable M μ := Integrable.of_bound
    ((Real.continuous_rpow_const hs.le).measurable.comp hMeas).aestronglyMeasurable
    (B^s) (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hMnonneg x)] using hMB x)
  have hI : Integrable (fun x => ε^s + A.indicator (fun _ : Ω => B^s) x) μ :=
    (integrable_const _).add ((integrable_const _).indicator hA)
  have hPoint (x : Ω) : M x ≤ ε^s + A.indicator (fun _ : Ω => B^s) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact (hMB x).trans (le_add_of_nonneg_left (Real.rpow_nonneg hε.le _))
    · rw [indicator_of_notMem hx,add_zero]
      exact Real.rpow_le_rpow (abs_nonneg _) (le_of_not_ge hx) hs.le
  calc
    (∫ x, M x ∂μ) ≤ ∫ x, ε^s + A.indicator (fun _ : Ω => B^s) x ∂μ :=
      integral_mono hMI hI hPoint
    _ = ε^s + B^s * μ.real A := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
        integral_const, integral_indicator_const _ hA]
      simp [measureReal_def, mul_comm]
    _ ≤ ε^s + B^s*C * ∫ x, F x ∂μ := by
      rw [mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hTail μ X hNorm hRe hInt)
        (Real.rpow_nonneg hB s))

/-- Convergence of the real fractional-power gap forces vanishing absolute
imaginary moments, also for sample spaces that change with the matrix size. -/
theorem tendsto_integral_abs_im_rpow_of_fractional_gap {β s B : ℝ}
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 0 < s) (hB : 0 ≤ B)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℂ) (hX : ∀ n, Measurable (X n))
    (hNorm : ∀ n x, ‖X n x‖ ≤ B) (hRe : ∀ n x, 0 ≤ (X n x).re)
    (hInt : ∀ n, Integrable (fun x => ((X n x)^(β:ℂ)).re-(X n x).re^β) (μ n))
    (hGap : Tendsto (fun n => ∫ x, ((X n x)^(β:ℂ)).re-(X n x).re^β ∂(μ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |(X n x).im|^s ∂(μ n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := (ε/2)^s⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδpow : δ^s = ε/2 := by
    unfold δ
    rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ hs.ne',Real.rpow_one]
  obtain ⟨C, _, hMoment⟩ := exists_integral_abs_im_rpow_le_fractional_gap hβ hβ₁ hs hB hδ
  have hLimit : Tendsto (fun n => C * ∫ x, ((X n x)^(β:ℂ)).re-(X n x).re^β ∂(μ n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul hGap
  filter_upwards [hLimit.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))] with n hn
  have hPos : 0 ≤ ∫ x, |(X n x).im|^s ∂(μ n) :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hPos]
  exact (hMoment (μ n) (X n) (hX n) (hNorm n) (hRe n) (hInt n)).trans_lt (by
    rw [hδpow]
    linarith [mem_Iio.mp hn])

end LevyProbe
