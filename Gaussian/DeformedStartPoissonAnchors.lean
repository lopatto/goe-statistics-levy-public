module

public import Gaussian.SpectralMeasureStieltjes
public import Gaussian.GOEWeylDisplacement
import Gaussian.GOEConditioning

/-! Broad Poisson regularity survives the initial Gaussian perturbation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace LevyProbe

/-- A uniform pole displacement below a quarter of the height preserves
both imaginary transform bounds with absolute constants. -/
theorem im_stieltjesVector_compare_of_pole_displacement
    {n : ℕ} {v d : Fin n → ℝ} {z : ℂ} (hz : 0 < z.im) {b : ℝ}
    (hb : 0 ≤ b) (hbz : b ≤ z.im/4) (hP : ∀ i, |v i-d i| ≤ b) :
    (stieltjesVector d z).im/2 ≤ (stieltjesVector v z).im ∧
      (stieltjesVector v z).im ≤ 2*(stieltjesVector d z).im := by
  let f := fun x => (spectralCauchyKernel z x).im
  have hExtract (x : Fin n → ℝ) : (stieltjesVector x z).im = (n : ℝ)⁻¹*∑ i, f (x i) := by
    rw [stieltjesVector,Fintype.card_fin,← Complex.ofReal_natCast,← Complex.ofReal_inv,
      Complex.im_ofReal_mul,Complex.im_sum]
    rfl
  have hPos (x : ℝ) : 0 ≤ f x := by unfold f; rw [spectralCauchyKernel_im]; positivity
  have hRel : 2*b/z.im ≤ 1/2 := (div_le_iff₀ hz).mpr (by linarith only [hbz])
  have hComp (i : Fin n) : f (d i)/2 ≤ f (v i) ∧ f (v i) ≤ 2*f (d i) := by
    have hD := (Complex.abs_im_le_norm (spectralCauchyKernel z (v i)-spectralCauchyKernel z (d i))).trans
      ((norm_spectralCauchyKernel_sub_le_im_of_close hz hb (by linarith only [hbz,hz]) (hP i)).trans
        (mul_le_mul_of_nonneg_right hRel (hPos (d i))))
    rw [Complex.sub_im,abs_le] at hD
    change -(1/2*f (d i)) ≤ f (v i)-f (d i) ∧ f (v i)-f (d i) ≤ 1/2*f (d i) at hD
    exact ⟨by linarith only [hD.1],by linarith only [hD.2,hPos (d i)]⟩
  rw [hExtract,hExtract]
  constructor
  · have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hComp i).1)
    rw [← Finset.sum_div] at hSum
    exact (show (n : ℝ)⁻¹*(∑ i, f (d i))/2 = (n : ℝ)⁻¹*((∑ i, f (d i))/2) by ring).le.trans
      (mul_le_mul_of_nonneg_left hSum (by positivity))
  · have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hComp i).2)
    rw [← Finset.mul_sum] at hSum
    exact (mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq (by ring)

/-- The actual deformed Gaussian start inherits the broad Poisson anchors
whenever the initial Weyl displacement is smaller than a quarter height. -/
theorem eventually_gaussianFrom_start_broadPoisson_arbitraryPowerTail {q : ℝ} (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : UpperEntries n) (s G H E U c : ℝ),
      0 < s → 0 < G → 3*Real.sqrt s ≤ G/4 →
      (∀ η ∈ Icc G H, c ≤ (stieltjesVector (ascendingGOEEigenvalue D) ⟨E,η⟩).im ∧
        (stieltjesVector (ascendingGOEEigenvalue D) ⟨E,η⟩).im ≤ U) →
      (gaussianFrom D s).real {X | ∃ η ∈ Icc G H,
        (stieltjesVector (ascendingGOEEigenvalue X) ⟨E,η⟩).im < c/2 ∨
        2*U < (stieltjesVector (ascendingGOEEigenvalue X) ⟨E,η⟩).im} ≤ (n : ℝ)^(-q) := by
  filter_upwards [eventually_gaussianFrom_weyl_displacement_arbitraryPowerTail hq] with n hN
  intro D s G H E U c hs hG hSmall hStart
  let _ : IsProbabilityMeasure (gaussianFrom D s) := gaussianFrom_probability D s
  refine (measureReal_mono ?_).trans (hN D hs)
  intro X hBad
  by_contra hNo
  have hGood (i : Fin n) : |ascendingGOEEigenvalue X i-ascendingGOEEigenvalue D i| < 3*Real.sqrt s :=
    lt_of_not_ge (fun hi => hNo ⟨i,hi⟩)
  obtain ⟨η,hη,hFail⟩ := hBad
  have hz : 0 < (⟨E,η⟩ : ℂ).im := hG.trans_le hη.1
  have hB : 3*Real.sqrt s ≤ (⟨E,η⟩ : ℂ).im/4 :=
    hSmall.trans (div_le_div_of_nonneg_right hη.1 (by norm_num))
  have hComp := im_stieltjesVector_compare_of_pole_displacement hz (by positivity) hB
    (fun i => (hGood i).le)
  have hInit := hStart η hη
  rcases hFail with hFail | hFail
  · linarith only [hInit.1,hComp.1,hFail]
  · linarith only [hInit.2,hComp.2,hFail]

end LevyProbe
