module

public import Gaussian.DeformedShiftLoopStability
public import Gaussian.DeformedShiftT1QuadraticScale
public import Gaussian.DeformedShiftT1NativeCubic
public import Gaussian.DeformedShiftT1DenominatorSum
public import Gaussian.DeformedShiftT1DenominatorErrorScale
public import Gaussian.DeformedShiftExpectedDenominatorHeightMoments
import Gaussian.GOEConditioning

/-! The actual T1 denominator and phase errors summed against their
native Ward powers. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- For the actual deformed law, the sum of T1 site errors separates
the two deletion variances from the signed denominator budget. -/
theorem sum_norm_deformedShift_native_T1_siteErrors_le_of_quadratic_budget
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im)
    {A M K : ℝ} (hA : 1 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha₁ : z.im ≤ 1) (hna : 1 ≤ (n : ℝ)*z.im) (hSize : K ≤ (n : ℝ)*z.im)
    (hFreeLo : 1/A ≤ |(deformedFreeStieltjesComplex u t z).im|)
    (hFreeHi : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ i : Fin n,
      ‖normalizedMinorResolventTrace w i z.re z.im-deformedFreeStieltjesComplex u t z‖ ≤
        K/((n : ℝ)*|z.im|))
    {B : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (s : ℝ)
    {x : ℝ} (hx : 0 ≤ x)
    (S : Fin n → Set (UpperEntries n)) (hS : ∀ i, MeasurableSet (S i))
    {E₂ e₂ : ℝ} (hE₂ : 0 ≤ E₂) :
    let μ := gaussianFrom u t
    let η := z.im
    let L := η+t*(1/A)/2
    let Q := K+1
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
    (∀ i : Fin n, ‖∫ w, deformedShiftT1Tilt μ f i s (zeroSites w {i})*
      (deformedShiftSchurDenominator w i z.re η-a₀ i)^2 ∂μ‖ ≤ E₂) →
    (n : ℝ)*E₂/L^2 ≤ e₂/((n : ℝ)*η^2) →
    (∑ i, ‖(∫ w, P i w*Gc i w ∂μ)-
      ((t : ℂ)/(a₀ i)^2)*(∫ w, W w*(m w-(∫ v, m v ∂μ)) ∂μ)‖) ≤
      4*M*((2*A)*(n : ℝ)*x+
        (e₂+C₃*((2*A)^3+(2*A)^2)+C₄*(4*A*Q)^4)/((n : ℝ)*η^2)) := by
  intro μ η L Q C₃ C₄ a₀ Gc P W m J Δ hp hMean hpS hFloor hDel hQuad hQuadBudget
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u t
  let N := (n : ℝ)
  let c := 1/A
  let F := Q*deformedShiftSchurScale N t η
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by change 1 ≤ (n : ℝ); exact_mod_cast (Nat.succ_le_of_lt hn)
  have hη : 0 < η := hz
  have hηabs : |z.im| = η := abs_of_pos hz
  have hc : 0 < c := by unfold c; positivity
  have hL : 0 < L := by unfold L; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hF : 0 ≤ F := by unfold F deformedShiftSchurScale; positivity
  have hT (i : Fin n) := measurable_deformedShiftT1Tilt μ hf i s
  have hTb (i : Fin n) (w : UpperEntries n) : ‖deformedShiftT1Tilt μ f i s w‖ ≤ 2 :=
    norm_deformedShiftT1Tilt_le f i s w
  have hZ (i : Fin n) := integral_deformedShiftT1Tilt_zeroSites_eq_zero (μ := μ) hf i s
  have hLoc (w : UpperEntries n) (hw : w ∈ G) (i : Fin n) :=
    hLocal w hw i
  have hMeanAbs : K/((n : ℝ)*|z.im|)+2/|z.im| * μ.real Gᶜ ≤ (1/A)/2 := by
    simpa only [hηabs] using hMean
  have ha₀L (i : Fin n) : L ≤ ‖a₀ i‖ := by
    have h := abs_height_add_half_densityTime_le_norm_of_deformedShift_reference_close u i ht.le hz.ne'
      hFreeLo ((norm_integral_deformedShiftSchurDenominator_sub_freeStieltjes_le
        u hu i ht.le hz.ne' hK hG (fun w hw => hLoc w hw i)).trans
        ((mul_le_mul_of_nonneg_left hMeanAbs ht.le).trans_eq (by ring)))
    simpa only [hηabs] using h
  let E₃ := C₃*(t^3/(N^2*η^2)+t^2/(N^2*η))+C₄*F^4/L
  let R (i : Fin n) := ‖(∫ w, P i w*Gc i w ∂μ)-
    ((t : ℂ)/(a₀ i)^2)*(∫ w, W w*(m w-(∫ v, m v ∂μ)) ∂μ)‖
  have hSite (i : Fin n) : R i ≤ (t/‖a₀ i‖^2)*x+E₂/‖a₀ i‖^3+E₃/‖a₀ i‖^4 := by
    let D (w : UpperEntries n) := deformedShiftSchurDenominator w i z.re η-a₀ i
    let U (w : UpperEntries n) := deformedShiftT1Tilt μ f i s (zeroSites w {i})
    have h₃ := norm_integral_deformedShiftT1_cubicRemainder_le_native u hu i ht hz
      (deformedShiftT1Tilt μ f i s) (hT i) (hTb i) hM hK
      (by simpa only [hηabs] using ha₁) (by simpa only [hηabs] using hna)
      (by simpa only [hηabs] using hSize) hFreeHi hG (fun w hw => hLoc w hw i)
      (by simpa only [hηabs] using hp) (hS i) (half_pos hL) (hFloor i)
      (norm_pos_iff.mp (hL.trans_le (ha₀L i)))
    simp only [hηabs] at h₃
    have hSq : Real.sqrt (μ.real (S i)ᶜ) ≤ η/L := by
      refine (Real.sqrt_le_sqrt (hpS i)).trans_eq ?_
      rw [Real.sqrt_sq (by positivity)]
    have h3c : (2/(L/2))*(deformedShiftSchurMomentConstant M 4)*F^4+
        (2/η)*(Real.sqrt (deformedShiftSchurMomentConstant M 8)*F^4*Real.sqrt (μ.real (S i)ᶜ))
        ≤ C₄*F^4/L := by
      refine ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSq (by positivity)) (by positivity))).trans_eq ?_)
      unfold C₄
      field_simp [hL.ne',hη.ne'] <;> ring
    have h₃' : ‖∫ w, U w*(D w^3/((a₀ i)^3*deformedShiftSchurDenominator w i z.re η)) ∂μ‖ ≤
        E₃/‖a₀ i‖^4 := by
      refine h₃.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      change 32*2*Q^3*(M+2)*(t^3/(N^2*η^2)+t^2/(N^2*η))+
        ((2/(L/2))*deformedShiftSchurMomentConstant M 4*F^4)+
        (2/η)*(Real.sqrt (deformedShiftSchurMomentConstant M 8)*F^4*Real.sqrt (μ.real (S i)ᶜ)) ≤ E₃
      unfold E₃ C₃
      rw [add_assoc]
      refine add_le_add (le_of_eq ?_) h3c
      ring
    have hi := norm_integral_minorPhase_centered_diagonalResolvent_sub_T1_main_le
      u hu i ht.le hz hf hB s
    exact hi.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hDel i) (by positivity))
      (div_le_div_of_nonneg_right (hQuad i) (by positivity))) h₃')
  have hWard (k : ℕ) : ((∑ i, ‖(a₀ i)⁻¹‖^(k+2))/N) ≤ 4*M/L^(k+1) := by
    simpa only [hηabs] using (deformedShift_expectedDenominator_heightWard_pow_le hn u hu ht hz.ne'
      hc hK hFreeLo hFreeHi hG hLoc k (by simpa only [hηabs] using hMean))
  have hC₃ : 0 ≤ C₃ := by unfold C₃; positivity
  have hC₄ : 0 ≤ C₄ := by
    unfold C₄
    exact add_nonneg (mul_nonneg (by norm_num) (deformedShiftSchurMomentConstant_pos hM 4).le)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hsum := sum_deformedShift_T1_site_bounds_le hn a₀ R ht.le hx
    hE₂ (show 0 ≤ E₃ by unfold E₃; positivity)
    hL (by positivity) hWard hSite
  have htL : t ≤ (2*A)*L := by
    unfold L
    have hA₀ : 0 < A := zero_lt_one.trans_le hA
    have he : (2*A)*(η+t*(1/A)/2) = 2*A*η+t := by field_simp [hA₀.ne']
    rw [he]
    exact le_add_of_nonneg_left (by positivity)
  have hηL : η ≤ L := le_add_of_nonneg_right (by positivity)
  have hF' : F ≤ (4*A*Q)*L/Real.sqrt (N*η) := by
    refine (mul_le_mul_of_nonneg_left (deformedShiftSchurScale_le_heightTime_floor hN ht.le hη hA) hQ).trans_eq ?_
    ring
  have hScale := deformedShift_T1_denominator_error_budget hN hη ht.le hL hηL
    (show 0 ≤ 2*A by positivity) htL hF (show 0 ≤ 4*A*Q by positivity) hF' (p := 0)
    (by positivity) (by rw [mul_zero]; exact hη.le) (C₂ := 0) (by norm_num)
    hC₃ hC₄ (show 0 ≤ (0:ℝ) by norm_num)
  simp only [zero_mul,add_zero,zero_add] at hScale
  have hE₃ : N*(E₃/L^3) ≤ (C₃*((2*A)^3+(2*A)^2)+C₄*(4*A*Q)^4)/(N*η^2) := by
    exact (by unfold E₃; ring : N*(E₃/L^3) =
      N*(C₃*((t^3/(N^2*η^2)+t^2/(N^2*η))/L^3)+C₄*(F^4/L^4))).trans_le hScale
  have hBig : N*(E₂/L^2+E₃/L^3) ≤
      (e₂+C₃*((2*A)^3+(2*A)^2)+C₄*(4*A*Q)^4)/(N*η^2) := by
    rw [mul_add,← mul_div_assoc]
    exact (add_le_add hQuadBudget hE₃).trans_eq (by ring)
  have hFirst : N*(t*x/L) ≤ (2*A)*N*x := by
    have he := (div_le_iff₀ hL).2 htL
    rw [show t*x/L = (t/L)*x by ring]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hx) hN.le).trans_eq (by ring)
  change (∑ i, R i) ≤ _
  refine hsum.trans ?_
  change N*(4*M)*(t*x/L+E₂/L^2+E₃/L^3) ≤ _
  rw [show N*(4*M)*(t*x/L+E₂/L^2+E₃/L^3) =
    (4*M)*(N*(t*x/L)+N*(E₂/L^2+E₃/L^3)) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add hFirst hBig) (by positivity)

/-- The half-height native local law gives the original explicit T1
quadratic constant. -/
theorem sum_norm_deformedShift_native_T1_siteErrors_le
    {n : ℕ} (hn : 0 < n) (u : UpperEntries n)
    (hu : ∀ i j, i ≠ j → symmetricFill u i j = 0)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 0 < z.im)
    {A M K : ℝ} (hA : 1 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha₁ : z.im ≤ 1) (hna : 1 ≤ (n : ℝ)*z.im) (hSize : K ≤ (n : ℝ)*z.im)
    (hFreeLo : 1/A ≤ |(deformedFreeStieltjesComplex u t z).im|)
    (hFreeHi : |(deformedFreeStieltjesComplex u t z).im| ≤ M)
    {G : Set (UpperEntries n)} (hG : MeasurableSet G)
    (hLocal : ∀ w ∈ G, ∀ i : Fin n, ∀ v ∈ insert z (Metric.sphere z (z.im/2)),
      ‖normalizedMinorResolventTrace w i v.re v.im-deformedFreeStieltjesComplex u t v‖ ≤
        K/((n : ℝ)*|v.im|))
    {B : ℝ} {f : ℝ → ℝ} (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (s : ℝ)
    {x : ℝ} (hx : 0 ≤ x)
    (S : Fin n → Set (UpperEntries n)) (hS : ∀ i, MeasurableSet (S i)) :
    let μ := gaussianFrom u t
    let η := z.im
    let L := η+t*(1/A)/2
    let Q := K+1
    let C₂ := 32*Q^2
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
        (C₂*(2*A)^2+C₃*((2*A)^3+(2*A)^2)+C₄*(4*A*Q)^4)/((n : ℝ)*η^2)) := by
  intro μ η L Q C₂ C₃ C₄ a₀ Gc P W m J Δ hp hMean hpS hFloor hDel
  let N := (n : ℝ)
  let E₂ := C₂*t^2/(N^2*η^2)
  let e₂ := C₂*(2*A)^2
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ N := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hn)
  have hL : 0 < L := by unfold L; positivity
  have hP₂ : μ.real Gᶜ ≤ 1/N^2 := by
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
    have he : (2*A)*(η+t*(1/A)/2) = 2*A*η+t := by field_simp [hA₀.ne']
    rw [he]
    exact le_add_of_nonneg_left (by positivity)
  have hQuad (i : Fin n) : ‖∫ w, deformedShiftT1Tilt μ f i s (zeroSites w {i})*
      (deformedShiftSchurDenominator w i z.re η-a₀ i)^2 ∂μ‖ ≤ E₂ := by
    have h := norm_integral_mul_sq_centered_deformedShiftSchurDenominator_le_native
      u hu i ht hz (deformedShiftT1Tilt μ f i s) (measurable_deformedShiftT1Tilt μ hf i s)
      (norm_deformedShiftT1Tilt_le f i s) (integral_deformedShiftT1Tilt_zeroSites_eq_zero (μ := μ) hf i s)
      hK hG hP₂ (fun w hw => hLocal w hw i)
    exact h.trans_eq (by unfold E₂ C₂ Q N η; ring)
  have hE₂ : 0 ≤ E₂ := by unfold E₂ C₂; positivity
  have hBudget : N*E₂/L^2 ≤ e₂/(N*η^2) := by
    have hT := pow_le_pow_left₀ (by positivity : 0 ≤ t/L) ((div_le_iff₀ hL).2 htL) 2
    unfold E₂ e₂
    rw [show N*(C₂*t^2/(N^2*η^2))/L^2 = (C₂/(N*η^2))*(t/L)^2 by
      field_simp [hN.ne',hL.ne',hz.ne']]
    exact (mul_le_mul_of_nonneg_left hT (by unfold C₂; positivity)).trans_eq (by ring)
  exact sum_norm_deformedShift_native_T1_siteErrors_le_of_quadratic_budget hn u hu ht hz
    hA hM hK ha₁ hna hSize hFreeLo hFreeHi hG (fun w hw i => hLocal w hw i z (mem_insert _ _))
    hf hB s hx S hS hE₂ hp hMean hpS hFloor hDel hQuad hBudget

end LevyProbe
