module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Principal real powers on the closed right half-plane. -/

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace LevyProbe

private theorem slitPlane_of_re_nonneg_of_norm_pos {z : ℂ} (hz : 0 ≤ z.re) (h : 0 < ‖z‖) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! hh
  have hz0 : z = 0 := Complex.ext (le_antisymm hh.1 hz) hh.2
  simp [hz0] at h

private theorem norm_cpow_derivative_le {z : ℂ} {p d : ℝ}
    (hp₁ : p ≤ 1) (hd : 0 < d) (hDz : d ≤ ‖z‖) :
    ‖(p : ℂ) * z ^ ((p : ℂ) - 1)‖ ≤ |p| * d^(p-1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_cpow_real]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hd hDz (sub_nonpos.mpr hp₁)) (abs_nonneg _)

private theorem convex_re_ge (a : ℝ) : Convex ℝ {z : ℂ | a ≤ z.re} :=
  (convex_Ici a).linear_preimage Complex.reCLM.toLinearMap

private theorem norm_sub_le_of_mem_segment {x y z : ℂ} (hz : z ∈ segment ℝ x y) :
    ‖z-x‖ ≤ ‖x-y‖ ∧ ‖z-y‖ ≤ ‖x-y‖ := by
  rcases hz with ⟨a,b,ha,hb,hab,hw⟩
  have ha₁ : a ≤ 1 := by linarith
  have hb₁ : b ≤ 1 := by linarith
  have hx : z-x = b • (y-x) := by
    calc
      _ = a • x + b • y - (a+b) • x := by rw [hab, one_smul, hw]
      _ = _ := by rw [add_smul, smul_sub]; abel
  have hy : z-y = a • (x-y) := by
    calc
      _ = a • x + b • y - (a+b) • y := by rw [hab, one_smul, hw]
      _ = _ := by rw [add_smul, smul_sub]; abel
  constructor
  · rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, norm_sub_rev y x]
    exact mul_le_of_le_one_left (norm_nonneg _) hb₁
  · rw [hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) ha₁

/-- `bulkpowerholder`: the principal power is Hölder on the full closed right half-plane. -/
theorem norm_cpow_real_sub_le_on_right {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {x y : ℂ} (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) :
    ‖x ^ (p : ℂ) - y ^ (p : ℂ)‖ ≤ 4 * ‖x-y‖^p := by
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hp.ne']
  let d := ‖x-y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  by_cases hnear : max ‖x‖ ‖y‖ ≤ 2*d
  · have hmax : (2*d)^p ≤ 2*d^p := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd.le _)
      calc
        (2 : ℝ)^p ≤ 2^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp₁.le
        _ = _ := Real.rpow_one _
    have hc (z : ℂ) (hz : ‖z‖ ≤ max ‖x‖ ‖y‖) : ‖z ^ (p : ℂ)‖ ≤ 2*d^p := by
      rw [Complex.norm_cpow_real]
      exact (Real.rpow_le_rpow (norm_nonneg _) (hz.trans hnear) hp.le).trans hmax
    calc
      _ ≤ ‖x ^ (p : ℂ)‖ + ‖y ^ (p : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2*d^p + 2*d^p := add_le_add (hc x (le_max_left ..)) (hc y (le_max_right ..))
      _ = _ := by dsimp [d]; ring
  · let S := segment ℝ x y
    have hS : Convex ℝ S := convex_segment x y
    have hre (z : ℂ) (hz : z ∈ S) : 0 ≤ z.re :=
      (convex_re_ge 0).segment_subset (show x ∈ {z : ℂ | 0 ≤ z.re} from hx)
        (show y ∈ {z : ℂ | 0 ≤ z.re} from hy) hz
    have hnorm (z : ℂ) (hz : z ∈ S) : d ≤ ‖z‖ := by
      obtain ⟨hX,hY⟩ := norm_sub_le_of_mem_segment hz
      have hb (w : ℂ) (hw : ‖z-w‖ ≤ d) : ‖w‖ ≤ ‖z‖ + d := by
        calc
          _ ≤ ‖w-z‖ + ‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (w-z) z
          _ ≤ _ := by rw [norm_sub_rev w z, add_comm]; exact add_le_add le_rfl hw
      have h := max_le (hb x hX) (hb y hY)
      linarith only [h, lt_of_not_ge hnear]
    have hdiff (z : ℂ) (hz : z ∈ S) :
        HasDerivWithinAt (fun w : ℂ => w ^ (p : ℂ)) ((p : ℂ) * z ^ ((p : ℂ)-1)) S z :=
      (Complex.hasStrictDerivAt_cpow_const
        (slitPlane_of_re_nonneg_of_norm_pos (hre z hz) (hd.trans_le (hnorm z hz)))).hasDerivAt.hasDerivWithinAt
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
      (fun z hz => by
        have h := norm_cpow_derivative_le (p := p) hp₁.le hd (hnorm z hz)
        rwa [abs_of_nonneg hp.le] at h) hS
      (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
    have hmul : d^(p-1)*d = d^p := by
      conv_lhs => rhs; rw [← Real.rpow_one d]
      rw [← Real.rpow_add hd]
      congr 1
      ring
    calc
      _ ≤ (p*d^(p-1))*d := hmv
      _ = p*d^p := by rw [mul_assoc, hmul]
      _ ≤ 4 * d^p := mul_le_mul_of_nonneg_right (by linarith only [hp₁]) (Real.rpow_nonneg hd.le _)

/-- `diagonal`, `replacedenom`: a real power bound on a half-plane uniformly away from zero. -/
theorem lipschitzOnWith_cpow_real_re_ge {p δ : ℝ} (hp : p ≤ 1) (hδ : 0 < δ) :
    LipschitzOnWith (Real.toNNReal (|p| * δ^(p-1))) (fun z : ℂ => z ^ (p : ℂ))
      {z : ℂ | δ ≤ z.re} := by
  have hder (z : ℂ) (hz : z ∈ {z : ℂ | δ ≤ z.re}) :
      HasDerivWithinAt (fun w : ℂ => w ^ (p : ℂ)) ((p : ℂ) * z ^ ((p : ℂ)-1))
        {z : ℂ | δ ≤ z.re} z :=
    (Complex.hasStrictDerivAt_cpow_const (Complex.mem_slitPlane_iff.2
      (Or.inl (hδ.trans_le hz)))).hasDerivAt.hasDerivWithinAt
  let L := Real.toNNReal (|p| * δ^(p-1))
  have hL : (L : ℝ) = |p| * δ^(p-1) := Real.coe_toNNReal _ (by positivity)
  have hderBound (z : ℂ) (hz : z ∈ {z : ℂ | δ ≤ z.re}) :
      ‖(p : ℂ) * z ^ ((p : ℂ)-1)‖₊ ≤ L := by
    apply NNReal.coe_le_coe.1
    rw [coe_nnNorm, hL]
    exact norm_cpow_derivative_le hp hδ (hz.trans (Complex.re_le_norm z))
  exact (convex_re_ge δ).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hder hderBound

/-- `expectationfnear2`: a real shift bounds the Lipschitz constant of the
fractional power on the closed right half-plane. -/
theorem lipschitzOnWith_cpow_shift_right {p δ : ℝ} (hp : 0 < p) (hp₁ : p < 1) (hδ : 0 < δ) :
    LipschitzOnWith (Real.toNNReal (p*δ^(p-1))) (fun z : ℂ => (z+(δ:ℂ)) ^ (p : ℂ))
      {z : ℂ | 0 ≤ z.re} := by
  have hLip := lipschitzOnWith_cpow_real_re_ge hp₁.le hδ
  rw [abs_of_nonneg hp.le] at hLip
  apply lipschitzOnWith_iff_norm_sub_le.2
  intro z hz w hw
  have hz' : z + (δ : ℂ) ∈ {z : ℂ | δ ≤ z.re} := by
    change δ ≤ (z + (δ : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    exact le_add_of_nonneg_left hz
  have hw' : w + (δ : ℂ) ∈ {z : ℂ | δ ≤ z.re} := by
    change δ ≤ (w + (δ : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    exact le_add_of_nonneg_left hw
  simpa only [add_sub_add_right_eq_sub] using
    (lipschitzOnWith_iff_norm_sub_le.1 hLip) hz' hw'


/-- `diagonal`, `replacedenom`: the inverse-power cap from a positive real-part lower bound. -/
theorem norm_cpow_neg_real_le_of_re_ge {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ)
    {z : ℂ} (hz : δ ≤ z.re) :
    ‖z ^ (-(p : ℝ) : ℂ)‖ ≤ δ^(-p) := by
  rw [← Complex.ofReal_neg, Complex.norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos hδ (hz.trans (Complex.re_le_norm z)) (neg_nonpos.mpr hp)

/-- `diagonal`, `replacedenom`: the Lipschitz estimate for inverse powers when
both denominators have real parts at least the same positive cutoff. -/
theorem norm_cpow_neg_real_sub_le_of_re_ge {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ)
    {z w : ℂ} (hz : δ ≤ z.re) (hw : δ ≤ w.re) :
    ‖z ^ (-(p : ℝ) : ℂ) - w ^ (-(p : ℝ) : ℂ)‖ ≤ p*δ^(-p-1)*‖z-w‖ := by
  have hL := lipschitzOnWith_cpow_real_re_ge (p := -p) (by linarith only [hp]) hδ
  have h := (lipschitzOnWith_iff_norm_sub_le.1 hL) (x := z) (y := w) hz hw
  rw [abs_neg, abs_of_nonneg hp, Real.coe_toNNReal _ (by positivity)] at h
  simpa only [Complex.ofReal_neg] using h

end LevyProbe
