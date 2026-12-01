module

public import Gaussian.DeformedShiftT1MeasuredAggregate
public import Gaussian.DeformedShiftT1QuadraticClippedScale

/-! The original short-time assumption absorbs the smaller horizontal
Cauchy radius in the stack of signed T1 site estimates. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- The clipped native Cauchy radius either equals half the height or
is large enough compared with the actual quadratic deformed time. -/
theorem deformedShift_T1_clippedRadius_properties {a r t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hr₁ : r ≤ 1) (ht : t ≤ r^2) :
    let R := min (a/2) (r/4)
    0 < R ∧ R ≤ a/2 ∧ (a ≤ 2*R ∨ t ≤ 4*R) := by
  intro R
  refine ⟨lt_min (half_pos ha) (by positivity),min_le_left _ _,?_⟩
  rcases le_total (a/2) (r/4) with h | h
  · left
    unfold R
    rw [min_eq_left h]
    linarith only
  · right
    unfold R
    rw [min_eq_right h]
    calc
      t ≤ r^2 := ht
      _ ≤ r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.2 hr₁)]
      _ = _ := by ring

/-- The complete native T1 site sum on a clipped Cauchy disk keeps the
same power rates and uses the actual measured Schur denominator floors. -/
theorem sum_norm_deformedShift_native_T1_siteErrors_le_of_radius
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im)
    {A M K R : ℝ} (hA : 1 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha₁ : z.im ≤ 1) (hna : 1 ≤ (n : ℝ)*z.im) (hSize : K ≤ (n : ℝ)*z.im)
    (hFreeLo : 1/A ≤ |(deformedFreeStieltjesComplex u t z).im|)
    (hFreeHi : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    (hR : 0 < R) (hRη : R ≤ z.im/2) (hClip : z.im ≤ 2*R ∨ t ≤ 4*R)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ i : Fin n, ∀ v ∈ insert z (Metric.sphere z R),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|))
    {B : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (s : ℝ)
    {x : ℝ} (hx : 0 ≤ x)
    (S : Fin n → Set (UpperEntries n)) (hS : ∀ i, MeasurableSet (S i)) :
    let μ := gaussianFrom u t
    let η := z.im
    let L := η+t*(1/A)/2
    let Q := K+1
    let C₂ := 128*Q^2*(2*A+1)^2
    let C₃ := 64*Q^3*(M+2)
    let C₄ := 4*deformedShiftSchurMomentConstant M 4+2*Real.sqrt (deformedShiftSchurMomentConstant M 8)
    let a₀ (i : Fin n) := ∫ w, deformedShiftSchurDenominator w i z.re η ∂μ
    let Gc (i : Fin n) (w : UpperEntries n) := diagonalResolvent w i z.re η-
      ∫ v, diagonalResolvent v i z.re η ∂μ
    let P (i : Fin n) := deformedShiftMinorPhase μ f i s
    let W := shiftSpectralPhase μ f s
    let m (w : UpperEntries n) := traceResolvent w z.re η
    let J (i : Fin n) := deformedShiftDeletionTrace i z
    let Δ (i : Fin n) := deformedShiftDeletionStatistic μ f i
    μ.real Gᶜ ≤ (η/(n : ℝ))^8 →
    K/((n : ℝ)*η)+2/η*μ.real Gᶜ ≤ (1/A)/2 →
    (∀ i, μ.real (S i)ᶜ ≤ (η/L)^2) →
    (∀ i w, w ∈ S i → L/2 ≤ ‖deformedShiftSchurDenominator w i z.re η‖) →
    (∀ i : Fin n, Real.sqrt (∫ w, ‖J i w-(∫ v, J i v ∂μ)‖^2 ∂μ)/(n : ℝ)+
      |s| * Real.sqrt (∫ w, (Δ i w)^2 ∂μ)*Real.sqrt (∫ w, ‖m w-(∫ v, m v ∂μ)‖^2 ∂μ) ≤ x) →
    (∑ i, ‖(∫ w, P i w*Gc i w ∂μ)-
      ((t : ℂ)/(a₀ i)^2)*(∫ w, W w*(m w-(∫ v, m v ∂μ)) ∂μ)‖) ≤
      4*M*((2*A)*(n : ℝ)*x+
        (C₂+C₃*((2*A)^3+(2*A)^2)+C₄*(4*A*Q)^4)/((n : ℝ)*η^2)) := by
  intro μ η L Q C₂ C₃ C₄ a₀ Gc P W m J Δ hp hMean hpS hFloor hDel
  let N := (n : ℝ)
  let p := μ.real Gᶜ
  let E₂ := 2*t^2*((K/(N*η))^2+(2/η)^2*p)+
    2*(2*t^2/N)*(2*K/(N*η*R)+(5/η^2)*p)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hn)
  have hP₂ : p ≤ 1/N^2 := by
    calc
      _ ≤ (η/N)^8 := hp
      _ ≤ (η/N)^2 := pow_le_pow_of_le_one (by positivity)
        ((div_le_one hN).2 (ha₁.trans hN₁)) (by decide)
      _ = η^2/N^2 := by rw [div_pow]
      _ ≤ _ := div_le_div_of_nonneg_right (by
        simpa only [one_pow] using pow_le_pow_left₀ hz.le ha₁ 2) (by positivity)
  have htL : t ≤ (2*A)*L := by
    unfold L
    have hA₀ : 0 < A := zero_lt_one.trans_le hA
    rw [show (2*A)*(η+t*(1/A)/2) = 2*A*η+t by field_simp [hA₀.ne']]
    exact le_add_of_nonneg_left (by positivity)
  have hLoc (i : Fin n) (w : UpperEntries n) (hw : w ∈ G) := hLocal w hw i z (mem_insert _ _)
  have hQ₂ (i : Fin n) : ‖∫ w, deformedShiftT1Tilt μ f i s (zeroSites w {i})*
      (deformedShiftSchurDenominator w i z.re η-a₀ i)^2 ∂μ‖ ≤ E₂ := by
    have hS := integral_norm_minorSquare_sub_freeDeriv_le_of_radius u i ht hz.ne' hK hR
      (by simpa only [abs_of_pos hz] using hRη) hG (fun w hw v hv => hLocal w hw i v (mem_insert_of_mem _ hv))
    rw [abs_of_pos hz] at hS
    exact norm_integral_mul_sq_centered_deformedShiftSchurDenominator_le_of_squareTrace_error
      u hu i ht hz (deformedShiftT1Tilt μ f i s) (measurable_deformedShiftT1Tilt μ hf i s)
      (norm_deformedShiftT1Tilt_le f i s) (integral_deformedShiftT1Tilt_zeroSites_eq_zero (μ := μ) hf i s)
      hK hG (fun w hw => by simpa only [abs_of_pos hz] using hLoc i w hw) hS
  have hE₂ : 0 ≤ E₂ := by unfold E₂ p; positivity
  have hScale := deformedShift_T1_quadraticClipped_budget_le hN₁ hz ht.le hR
    (show η ≤ L by exact le_add_of_nonneg_right (by positivity))
    (show 0 ≤ 2*A by positivity) htL hK (show 0 ≤ (2:ℝ) by norm_num) hP₂ hClip
  have hQB : N*E₂/L^2 ≤ C₂/(N*η^2) := by
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hScale hN.le).trans_eq ?_
    unfold C₂ Q η
    field_simp [hN.ne',hz.ne']
    ring
  exact sum_norm_deformedShift_native_T1_siteErrors_le_of_quadratic_budget hn u hu ht hz
    hA hM hK ha₁ hna hSize hFreeLo hFreeHi hG (fun w hw i => hLoc i w hw)
    hf hB s hx S hS hE₂ hp hMean hpS hFloor hDel hQ₂ hQB

end LevyProbe
