module

public import Gaussian.ClassicalQuantileRigidity
public import Gaussian.TwoHeightCDFKernel
public import Gaussian.Subordination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Empirical CDFs, their vertical primitives, and the two-height error. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace LevyProbe

/-- The one-height Cauchy smoothed empirical CDF at energy `E`. -/
def cauchySpectralCDF {n : ℕ} (v : Fin n → ℝ) (E η : ℝ) : ℝ :=
  (∑ i, cauchyHalfLine η (v i-E))/(n : ℝ)

theorem empiricalSpectralCDF_eq_sum {n : ℕ} (v : Fin n → ℝ) (E : ℝ) :
    empiricalSpectralCDF v E = (∑ i, if v i ≤ E then 1 else 0)/(n : ℝ) := by
  classical
  unfold empiricalSpectralCDF
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem empiricalSpectralCDF_comp_equiv {n : ℕ} (v : Fin n → ℝ) (e : Fin n ≃ Fin n) (E : ℝ) :
    empiricalSpectralCDF (v ∘ e) E = empiricalSpectralCDF v E := by
  simp only [empiricalSpectralCDF_eq_sum, Function.comp_apply]
  rw [Equiv.sum_comp e (fun i => if v i ≤ E then (1 : ℝ) else 0)]

/-- The empirical CDF is independent of the spectral indexing. -/
theorem empiricalSpectralCDF_ascendingGOEEigenvalue_eq_eigenvalue {n : ℕ}
    (x : UpperEntries n) (E : ℝ) :
    empiricalSpectralCDF (ascendingGOEEigenvalue x) E =
      empiricalSpectralCDF (eigenvalue x) E := by
  classical
  have hrev : ascendingGOEEigenvalue x = sortedEigenvalue x ∘ Fin.revPerm := rfl
  rw [hrev, empiricalSpectralCDF_comp_equiv]
  obtain ⟨L, hL⟩ := (Set.finite_range (sortedEigenvalue x)).union
    (Set.finite_range (eigenvalue x)) |>.bddBelow
  have hs (i : Fin n) : L ≤ sortedEigenvalue x i :=
    hL (Set.mem_union_left _ (Set.mem_range_self i))
  have he (i : Fin n) : L ≤ eigenvalue x i :=
    hL (Set.mem_union_right _ (Set.mem_range_self i))
  unfold empiricalSpectralCDF
  have hc := spectralCount_eq_card_eigenvalue x L E
  unfold spectralCount at hc
  simpa only [Set.mem_Icc, hs, he, true_and] using congrArg (fun k : ℕ => (k : ℝ)/(n : ℝ)) hc

/-- The two-height extrapolated empirical CDF differs from the hard count
by at most four times the lower-height Poisson density multiplied by the height. -/
theorem abs_twoHeightCauchySpectralCDF_sub_empirical_le {n : ℕ} (hn : 0 < n)
    (x : UpperEntries n) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    |(2*cauchySpectralCDF (eigenvalue x) E η-cauchySpectralCDF (eigenvalue x) E (2*η)) -
      empiricalSpectralCDF (ascendingGOEEigenvalue x) E| ≤
        4*η*(traceResolvent x E η).im := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let d := fun i : Fin n => eigenvalue x i-E
  let g := fun i => twoHeightHalfLine η (d i)-(if d i ≤ 0 then 1 else 0)
  have hEq : (2*cauchySpectralCDF (eigenvalue x) E η -
        cauchySpectralCDF (eigenvalue x) E (2*η)) -
        empiricalSpectralCDF (ascendingGOEEigenvalue x) E =
      (∑ i, g i)/(n : ℝ) := by
    rw [empiricalSpectralCDF_ascendingGOEEigenvalue_eq_eigenvalue, empiricalSpectralCDF_eq_sum]
    unfold cauchySpectralCDF g twoHeightHalfLine
    simp only [d, sub_nonpos]
    rw [← mul_div_assoc, ← sub_div, ← sub_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [hEq, abs_div, abs_of_pos hN, traceResolvent_im_eq_sum,
    ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hN.le
  calc
    |∑ i, g i| ≤ ∑ i, |g i| := by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ g
    _ ≤ ∑ i, 4*η*(η/((eigenvalue x i-E)^2+η^2)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [g,d, ← mul_div_assoc, show 4*η*η = 4*η^2 by ring] using
        abs_twoHeightHalfLine_sub_indicator_le_poisson (d := d i) hη

/-- Differentiation in the smoothing height gives the real Cauchy kernel. -/
theorem hasDerivAt_cauchyHalfLine (d : ℝ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun t => cauchyHalfLine t d) (d/(d^2+η^2)/Real.pi) η := by
  have hd := (hasDerivAt_const η d).div (hasDerivAt_id η) hη.ne'
  have ht := (hd.arctan.div_const Real.pi).const_sub (1/2)
  unfold cauchyHalfLine
  convert ht using 1 <;> try rfl
  simp only [Pi.div_apply,id_eq,zero_mul,mul_one,zero_sub]
  have hden : 1+(d/η)^2 ≠ 0 := (show 0 < 1+(d/η)^2 by positivity).ne'
  have hden' : d^2+η^2 ≠ 0 := (show 0 < d^2+η^2 by positivity).ne'
  field_simp [hη.ne',hden,hden',Real.pi_pos.ne']
  <;> ring

/-- The real part of the normalized empirical transform is the real Cauchy average. -/
theorem traceResolvent_re_eq_sum {n : ℕ} (x : UpperEntries n) (E η : ℝ) :
    (traceResolvent x E η).re = (∑ i, (eigenvalue x i-E)/((eigenvalue x i-E)^2+η^2))/(n : ℝ) := by
  rw [traceResolvent_eq_stieltjesVector, stieltjesVector, Fintype.card_fin]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, zero_add, add_zero, sub_zero,
    neg_mul_neg, ← pow_two]
  rw [div_eq_inv_mul]
  simp

/-- The smoothed empirical counting function is a vertical primitive of
the real trace, with the exact factor `1/π`. -/
theorem hasDerivAt_cauchySpectralCDF_eigenvalue {n : ℕ} (x : UpperEntries n)
    (E : ℝ) {η : ℝ} (hη : 0 < η) :
    HasDerivAt (cauchySpectralCDF (eigenvalue x) E) ((traceResolvent x E η).re/Real.pi) η := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    hasDerivAt_cauchyHalfLine (eigenvalue x i-E) hη).div_const (n : ℝ)
  unfold cauchySpectralCDF
  convert h using 1
  rw [traceResolvent_re_eq_sum]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

end LevyProbe
