module

public import Gaussian.FiniteNativeSecondDensity
public import Gaussian.FiniteNativeBoundarySlopeTransfer
import Gaussian.NativeRealBoundaryRegularity

/-! Uniform first and second native density bounds under the original time scales. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

private theorem abs_deriv_freeDensity_native_real_le_of_stable
    {n : ℕ} [Nonempty (Fin n)] (u : UpperEntries n) {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (E : ℝ) (hY : 0 < (freeBranchPoint (eigenvalue u) ht (E : ℂ)).im)
    (hD : b ≤ (1-(t : ℂ)*inversePoleProductAverage (eigenvalue u)
      (freeBranchPoint (eigenvalue u) ht (E : ℂ)) (freeBranchPoint (eigenvalue u) ht (E : ℂ))).re) :
    |deriv (freeDensity u t) E| ≤ (1/(b*Real.pi))/t := by
  let v := eigenvalue u
  let w := freeBranchPoint v ht (E : ℂ)
  let m := stieltjesVector v w
  let K := inversePoleProductAverage v w w
  let D := (1 : ℂ)-(t : ℂ)*K
  have hDen : b ≤ ‖D‖ := hD.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hNon : D ≠ 0 := norm_pos_iff.mp (hb.trans_le hDen)
  have hChar : w-(t : ℂ)*m = (E : ℂ) :=
    characteristic_freeBranchPoint v ht (by rw [Complex.ofReal_im])
  have hIm : w.im = t*m.im := by
    have h := congrArg Complex.im hChar
    rw [Complex.sub_im,Complex.im_ofReal_mul,Complex.ofReal_im] at h
    linarith only [h]
  have hM : 0 < m.im := pos_of_mul_pos_left (by rwa [mul_comm,← hIm]) ht.le
  have hPole : ‖K‖ ≤ t⁻¹ := by
    refine (norm_inversePoleProductAverage_self_le_im_ratio v hY).trans_eq ?_
    change m.im/w.im=t⁻¹
    rw [hIm]
    field_simp [ht.ne',hM.ne']
  have hn : 0 < n := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin n))).isLt
  have hSt := hasDerivAt_freeBranchStieltjes_real v ht E hY hNon
  have hρ := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt E hSt).div_const Real.pi
  have he : (fun e : ℝ => (Complex.imCLM (stieltjesVector v (freeBranchPoint v ht (e : ℂ))))/Real.pi) =
      freeDensity u t := by
    funext e
    exact im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn u ht e
  have hDer : HasDerivAt (freeDensity u t) ((K/D).im/Real.pi) E := by
    change HasDerivAt (fun e : ℝ => Complex.imCLM (stieltjesVector v
      (freeBranchPoint v ht (e : ℂ)))/Real.pi) ((K/D).im/Real.pi) E at hρ
    rwa [he] at hρ
  rw [hDer.deriv,abs_div,abs_of_pos Real.pi_pos]
  refine (div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) Real.pi_pos.le).trans ?_
  rw [norm_div]
  calc
    _ ≤ (t⁻¹/b)/Real.pi := div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hPole (hb.trans_le hDen).le).trans
        (div_le_div_of_nonneg_left (by positivity) hb hDen)) Real.pi_pos.le
    _ = _ := by ring

/-- In the interior native bulk, the actual free density has uniformly
bounded first and second derivatives at the initial variance-time scales. -/
theorem eventually_freeDensity_native_first_second_bounds
    {δ A : ℝ} (hδ : 0 < δ) (hA : 1 < A) :
    let c := 1/A
    let b := min 1 (c/(A*(1+(4*A^2)^2)))
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (E₀ r η₀ t : ℝ),
      0 < r → r ≤ 1 → (n : ℝ)^(δ-1) ≤ η₀ → RegularAt u E₀ r η₀ 1 A →
      (n : ℝ)^δ*η₀ ≤ t → t ≤ (n : ℝ)^(-δ)*r^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      ∀ E ∈ Icc (E₀-r/2) (E₀+r/2),
        c/Real.pi ≤ freeDensity u t E ∧ freeDensity u t E ≤ A/Real.pi ∧
        DifferentiableAt ℝ (freeDensity u t) E ∧
        DifferentiableAt ℝ (deriv (freeDensity u t)) E ∧
        |deriv (freeDensity u t) E| ≤ (1/(b*Real.pi))/t ∧
        |deriv (deriv (freeDensity u t)) E| ≤ (2/(c*b^3*Real.pi))/t^2 := by
  intro c b
  let d := δ/2
  have hd : 0 < d := half_pos hδ
  have hdδ : d ≤ δ := half_le_self hδ.le
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; exact lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop 2, eventually_finiteNativeRealBoundary_stable hd
    (κ := (1/2 : ℝ)) (by norm_num) (by norm_num) hA] with n hn₂ hNative
  intro u E₀ r η₀ t hr hr₁ hEta hReg hT₀ hT₁ hDiag E hE
  have hn₀ : 0 < n := (by norm_num : 0 < (2 : ℕ)).trans_le hn₂
  let _ : Nonempty (Fin n) := ⟨⟨0,hn₀⟩⟩
  have hN : 1 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < (2 : ℕ)) hn₂)
  have hη : 0 < η₀ := (Real.rpow_pos_of_pos (zero_lt_one.trans hN) _).trans_le hEta
  have hEta' : (n : ℝ)^(d-1) ≤ η₀ :=
    (Real.rpow_le_rpow_of_exponent_le hN.le (sub_le_sub_right hdδ 1)).trans hEta
  have hT₀' : (n : ℝ)^d*η₀ ≤ t :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN.le hdδ) hη.le).trans hT₀
  have hrSq : r^2 ≤ r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]
  have hT₁' : t ≤ (n : ℝ)^(-d)*r := hT₁.trans
    (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN.le (neg_le_neg hdδ))
      hrSq (sq_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans hN).le _))
  have hScale : (n : ℝ)^(2*d)*η₀ < r := by
    rw [show 2*d = δ by unfold d; ring]
    exact (hT₀.trans hT₁).trans_lt ((mul_lt_mul_of_pos_right
      (Real.rpow_lt_one_of_one_lt_of_neg hN (neg_neg_of_pos hδ)) (sq_pos_of_pos hr)).trans_le
      (by simpa only [one_mul] using hrSq))
  obtain ⟨ht,hB⟩ := hNative hn₀ u E₀ r η₀ t hr hr₁ hEta' hScale hReg hT₀' hT₁' hDiag
  have hE' : E ∈ Icc (E₀-(1-1/2)*r) (E₀+(1-1/2)*r) := by
    simpa only [show (1-1/2 : ℝ)*r=r/2 by ring] using hE
  obtain ⟨hρLo,hρHi,hw,hStab⟩ := hB E hE'
  let v := eigenvalue u
  let w := freeBranchPoint v ht (E : ℂ)
  rw [finiteFreeRealBranch_of_pos v ht] at hw hStab
  have hNon : (1 : ℂ)-(t : ℂ)*inversePoleProductAverage v w w ≠ 0 := by
    intro h
    change b ≤ ((1 : ℂ)-(t : ℂ)*inversePoleProductAverage v w w).re at hStab
    rw [h,Complex.zero_re] at hStab
    exact (not_lt_of_ge hStab) hb
  have hMLo : c ≤ (stieltjesVector v w).im := by
    have hLower := hρLo
    rw [← im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn₀ u ht E] at hLower
    exact (div_le_div_iff_of_pos_right Real.pi_pos).mp hLower
  have hDer₂ := hasDerivAt_deriv_freeDensity_native_real u ht E hw hNon
  have hDer₂Bound := abs_deriv_deriv_freeDensity_native_real_le u ht hc hb E hMLo hStab
  have hDer₁ := hasDerivAt_freeBranchStieltjes_real v ht E hw hNon
  have hDiff₁ : DifferentiableAt ℝ (freeDensity u t) E := by
    have he : (fun e : ℝ => (stieltjesVector v (freeBranchPoint v ht (e : ℂ))).im/Real.pi) =
        freeDensity u t :=
      funext fun e => im_stieltjesVector_freeBranchPoint_div_pi_eq_freeDensity hn₀ u ht e
    rw [← he]
    exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt E hDer₁).div_const _).differentiableAt
  refine ⟨hρLo,hρHi,hDiff₁,hDer₂.differentiableAt,
    abs_deriv_freeDensity_native_real_le_of_stable u ht hb E hw hStab,?_⟩
  convert hDer₂Bound using 1
  ring

end LevyProbe
