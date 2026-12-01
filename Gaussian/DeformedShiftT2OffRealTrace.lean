module

public import Gaussian.DeformedShiftT2NearAxisTrace

/-! A bounded sample deletion observation for any measurable inner area
avoiding the real axis. Only the rank bound is needed for Fubini. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Function

namespace LevyProbe

def deformedShiftOffRealDeletionTrace {n : ℕ} (i : Fin n)
    (w : UpperEntries n) (p : ℝ × ℝ) : ℂ :=
  (Complex.I*(p.2:ℂ))⁻¹*deformedShiftT2NearAxisIntegrand i (fun _ => 1) w p

theorem deformedShiftOffRealDeletionTrace_eq {n : ℕ} (i : Fin n)
    (w : UpperEntries n) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    deformedShiftOffRealDeletionTrace i w p =
      deformedShiftDeletionTrace i ((p.1:ℂ)+(p.2:ℂ)*Complex.I) w := by
  have hC : Complex.I*(p.2:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hp)
  unfold deformedShiftOffRealDeletionTrace deformedShiftT2NearAxisIntegrand
  simp only [Complex.ofReal_one,mul_one,← mul_assoc,inv_mul_cancel₀ hC,one_mul]

theorem measurable_uncurry_deformedShiftOffRealDeletionTrace {n : ℕ} (i : Fin n) :
    Measurable (uncurry (deformedShiftOffRealDeletionTrace i)) := by
  have hC : Measurable (fun p : UpperEntries n × (ℝ × ℝ) => (Complex.I*(p.2.2:ℂ))⁻¹) :=
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_snd.comp measurable_snd))).inv
  exact hC.mul (measurable_uncurry_deformedShiftT2NearAxisIntegrand i measurable_const)

def deformedShiftT2OffRealTrace {n : ℕ} (i : Fin n)
    (A : ℝ × ℝ → ℂ) (S : Set (ℝ × ℝ)) (w : UpperEntries n) : ℂ :=
  ∫ p in S, A p*deformedShiftOffRealDeletionTrace i w p

theorem measurable_deformedShiftT2OffRealTrace {n : ℕ} (i : Fin n)
    {A : ℝ × ℝ → ℂ} (hA : Measurable A) (S : Set (ℝ × ℝ)) :
    Measurable (deformedShiftT2OffRealTrace i A S) :=
  (((hA.comp measurable_snd).mul (measurable_uncurry_deformedShiftOffRealDeletionTrace i)
    ).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict S)).measurable

theorem norm_deformedShiftT2OffRealTrace_integrand_le {n : ℕ} (i : Fin n)
    (A : ℝ × ℝ → ℂ) (w : UpperEntries n) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    ‖A p*deformedShiftOffRealDeletionTrace i w p‖ ≤ 2*‖A p‖/|p.2| := by
  rw [deformedShiftOffRealDeletionTrace_eq i w hp,norm_mul]
  let z : ℂ := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hz : z.im = p.2 := by simp [z,Complex.mul_im]
  have hTrace := norm_deformedShiftDeletionTrace_le i (z:=z) (by rw [hz]; exact hp) w
  rw [hz] at hTrace
  exact (mul_le_mul_of_nonneg_left hTrace (norm_nonneg _)).trans_eq (by ring)

theorem norm_deformedShiftT2OffRealTrace_le {n : ℕ} (i : Fin n)
    {A : ℝ × ℝ → ℂ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hN : ∀ p ∈ S, p.2 ≠ 0) (hI : IntegrableOn (fun p => 2*‖A p‖/|p.2|) S)
    (w : UpperEntries n) :
    ‖deformedShiftT2OffRealTrace i A S w‖ ≤ ∫ p in S, 2*‖A p‖/|p.2| := by
  apply norm_integral_le_of_norm_le hI
  filter_upwards [ae_restrict_mem hS] with p hp
  exact norm_deformedShiftT2OffRealTrace_integrand_le i A w (hN p hp)

theorem integral_deformedShiftT2_offReal_covariance_eq_centered_trace
    {n : ℕ} {μ : Measure (UpperEntries n)} [IsProbabilityMeasure μ]
    (i : Fin n) {W : UpperEntries n → ℂ} (hW : Measurable W) (hWI : Integrable W μ)
    {A : ℝ × ℝ → ℂ} (hA : Measurable A) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hN : ∀ p ∈ S, p.2 ≠ 0) (hE : IntegrableOn (fun p => 2*‖A p‖/|p.2|) S) :
    let b := deformedShiftT2OffRealTrace i A S
    (∫ p in S, A p*deformedShiftComplexDeletionCovariance μ i W ((p.1:ℂ)+(p.2:ℂ)*Complex.I)) =
      ∫ w, W w*(b w-(∫ v, b v ∂μ)) ∂μ := by
  intro b
  let J (w : UpperEntries n) (p : ℝ × ℝ) := A p*deformedShiftOffRealDeletionTrace i w p
  let C (w : UpperEntries n) := W w-(∫ v, W v ∂μ)
  let ν := (volume : Measure (ℝ × ℝ)).restrict S
  let z (p : ℝ × ℝ) := (p.1:ℂ)+(p.2:ℂ)*Complex.I
  let M := ∫ p in S, 2*‖A p‖/|p.2|
  have hC : Measurable C := hW.sub_const _
  have hCI : Integrable C μ := hWI.sub (integrable_const _)
  have hJM : Measurable (uncurry J) :=
    (hA.comp measurable_snd).mul (measurable_uncurry_deformedShiftOffRealDeletionTrace i)
  have hI : Integrable (fun p : UpperEntries n × (ℝ × ℝ) => C p.1*J p.1 p.2) (μ.prod ν) := by
    apply (hCI.norm.mul_prod hE).mono' ((hC.comp measurable_fst).mul hJM).aestronglyMeasurable
    have hν : ∀ᵐ p ∂μ.prod ν, p.2 ∈ S :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd hS)).mpr
        (Eventually.of_forall fun _ => ae_restrict_mem hS)
    filter_upwards [hν] with p hp
    change ‖C p.1*J p.1 p.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_deformedShiftT2OffRealTrace_integrand_le i A p.1 (hN p.2 hp)) (norm_nonneg _)
  have hInner (p : ℝ × ℝ) (hp : p ∈ S) :
      A p*deformedShiftComplexDeletionCovariance μ i W (z p) = ∫ w, C w*J w p ∂μ := by
    have hz : (z p).im ≠ 0 := by simpa [z,Complex.mul_im] using hN p hp
    let D := deformedShiftDeletionTrace i (z p)
    have hDI : Integrable D μ := (integrable_const (2/|(z p).im| : ℝ)).mono'
      (measurable_deformedShiftDeletionTrace i hz).aestronglyMeasurable
      (ae_of_all _ (norm_deformedShiftDeletionTrace_le i hz))
    have hWDI : Integrable (fun w => W w*D w) μ :=
      hWI.mul_bdd (measurable_deformedShiftDeletionTrace i hz).aestronglyMeasurable
        (ae_of_all _ (norm_deformedShiftDeletionTrace_le i hz))
    change A p*(∫ w, W w*(D w-(∫ v, D v ∂μ)) ∂μ) = _
    rw [integral_mul_sub_mean_eq_sub_mean_mul hWI hDI hWDI,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    change A p*(C w*D w) = C w*(A p*deformedShiftOffRealDeletionTrace i w p)
    rw [deformedShiftOffRealDeletionTrace_eq i w (hN p hp)]
    change A p*(C w*D w) = C w*(A p*D w)
    ring
  have hB (w : UpperEntries n) : ‖b w‖ ≤ M := norm_deformedShiftT2OffRealTrace_le i hS hN hE w
  have hBm : Measurable b := measurable_deformedShiftT2OffRealTrace i hA S
  have hBI : Integrable b μ := (integrable_const M).mono' hBm.aestronglyMeasurable (ae_of_all _ hB)
  have hWBI : Integrable (fun w => W w*b w) μ := hWI.mul_bdd hBm.aestronglyMeasurable (ae_of_all _ hB)
  change (∫ p in S, A p*deformedShiftComplexDeletionCovariance μ i W (z p)) = _
  calc
    _ = ∫ p, (∫ w, C w*J w p ∂μ) ∂ν := setIntegral_congr_fun hS hInner
    _ = ∫ w, (∫ p, C w*J w p ∂ν) ∂μ := (integral_integral_swap hI).symm
    _ = ∫ w, C w*b w ∂μ := by simp_rw [integral_const_mul]; rfl
    _ = _ := (integral_mul_sub_mean_eq_sub_mean_mul hWI hBI hWBI).symm

end LevyProbe
