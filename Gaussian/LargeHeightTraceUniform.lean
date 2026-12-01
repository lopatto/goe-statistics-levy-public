module

public import Gaussian.LargeHeightTraceProbability
import Gaussian.SchurFluctuationAveragingProbabilityMesh
import Gaussian.GOEConditioning
import Local.BulkMinorPowerMean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Upper-height trace control on a polynomial spectral rectangle. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- For `universalityperturbation2`, the trace remains microscopically
accurate all the way from a fixed positive height to any polynomial height
cutoff. The failure event is uniform in a fixed real interval and all the
heights of the rectangle, at one deterministic variance time. -/
theorem eventually_gaussianFrom_traceResponse_largeHeight_arbitraryPowerTail
    {H ε q : ℝ} (hH : 0 < H) (hε : 0 < ε) (p : ℕ) :
    ∃ W > 0, ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n)
      (s lo hi Y : ℝ), (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      0 < s → s ≤ H^2/2 → lo ≤ hi → hi-lo ≤ 1 →
      H ≤ Y → Y ≤ (n : ℝ)^p →
      (gaussianFrom u s).real {x | ∃ E ∈ Icc lo hi, ∃ η ∈ Icc H Y,
        W*(n : ℝ)^ε/((n : ℝ)*η) < ‖traceResolvent x E η-freeStieltjes u s E η‖} ≤
        (n : ℝ)^(-q) := by
  obtain ⟨K,hK,hpoint⟩ := exists_measureReal_gaussianFrom_traceResponse_largeHeight_le hH
  let W : ℝ := 2+6/H
  let Q : ℝ := q+2*(p : ℝ)+6
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSize : ∀ᶠ n : ℕ in atTop, H⁻¹ ≤ (n : ℝ) :=
    hCast.eventually (eventually_ge_atTop H⁻¹)
  have hKlarge : ∀ᶠ n : ℕ in atTop, K ≤ (n : ℝ)^ε :=
    ((tendsto_rpow_atTop hε).comp hCast).eventually_ge_atTop K
  have hLog : ∀ᶠ n : ℕ in atTop, |Real.log n| ≤ (n : ℝ)^ε := by
    have h := hCast.eventually ((isLittleO_log_rpow_atTop hε).bound one_pos)
    refine h.mono fun n hn => ?_
    simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hn
  have hTail := eventually_exp_neg_logSq_div_le_nat_rpow (by positivity : 0 < 2*Real.pi^2) Q
  refine ⟨W, by unfold W; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ), hSize,hKlarge,hLog,hTail]
    with n hn4 hSize hKlarge hLog hTail
  intro u s lo hi Y hDiag hs hsSmall hlo hWidth hHY hY
  let N := (n : ℝ)
  let U := N^ε
  let M := n^(p+2)
  let E := fun a : Fin (M+1) => intervalGridPoint lo hi M a
  let η := fun k : Fin (M+1) => intervalGridPoint H Y M k
  let μ := gaussianFrom u s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have hn : 0 < n := (show 0 < 4 by decide).trans_le hn4
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hN4 : 4 ≤ N := by unfold N; exact_mod_cast hn4
  have hN₁ : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 4).trans hN4
  have hU₁ : 1 ≤ U := Real.one_le_rpow hN₁ hε.le
  have hM : 0 < M := pow_pos hn _
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNH : 1 ≤ N*H := by
    have h := mul_le_mul_of_nonneg_right hSize hH.le
    rwa [inv_mul_cancel₀ hH.ne'] at h
  have hExp : Real.exp (-U^2/(2*Real.pi^2)) ≤ N^(-Q) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hLog 2
    rw [sq_abs] at h
    have hArg : -U^2/(2*Real.pi^2) ≤ -Real.log N^2/(2*Real.pi^2) := by
      rw [neg_div,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right h (by positivity))
    exact (Real.exp_le_exp.mpr hArg).trans hTail
  let bad (a k : Fin (M+1)) : Set (UpperEntries n) :=
    {x | 2*U/(N*η k) < ‖traceResolvent x (E a) (η k)-freeStieltjes u s (E a) (η k)‖}
  have hPt (a k : Fin (M+1)) : μ.real (bad a k) ≤ 4*N^(-Q) := by
    have hη := intervalGridPoint_mem_Icc hHY hM k
    have hη' : H ≤ η k := hη.1
    have hηpos := hH.trans_le hη'
    have hNη : 1 ≤ N*η k := hNH.trans (mul_le_mul_of_nonneg_left hη' hN.le)
    have hP := hpoint hn u hDiag (E := E a) (U := U)
      hs hsSmall hη' hNη (zero_le_one.trans hU₁)
    refine ((measureReal_mono ?_).trans hP).trans
      (mul_le_mul_of_nonneg_left hExp (by norm_num))
    intro x hx
    have hk : K ≤ U := hKlarge
    have hKU : U+K ≤ 2*U := by linarith only [hk]
    exact (div_le_div_of_nonneg_right hKU (mul_nonneg hN.le hηpos.le)).trans (le_of_lt hx)
  have hStep {width : ℝ} (hWidth : width ≤ N^p) : width/(M : ℝ) ≤ 1/N^2 := by
    refine (div_le_div_of_nonneg_right hWidth hMR.le).trans_eq ?_
    change N^p/((n^(p+2) : ℕ) : ℝ) = _
    rw [Nat.cast_pow, pow_add]
    change N^p/(N^p*N^2) = _
    field_simp [hN.ne',pow_ne_zero _ hN.ne']
  have hWidthE : hi-lo ≤ N^p := hWidth.trans (one_le_pow₀ hN₁)
  have hWidthη : Y-H ≤ N^p := (sub_le_self _ hH.le).trans hY
  have hSub : {x | ∃ e ∈ Icc lo hi, ∃ v ∈ Icc H Y,
      W*U/(N*v) < ‖traceResolvent x e v-freeStieltjes u s e v‖} ⊆
      ⋃ a, ⋃ k, bad a k := by
    intro x hx
    obtain ⟨e,he,v,hv,hx⟩ := hx
    obtain ⟨a,ha⟩ := exists_intervalGridPoint_dist_le he hM
    obtain ⟨k,hk⟩ := exists_intervalGridPoint_dist_le hv hM
    have hη : H ≤ η k := (intervalGridPoint_mem_Icc hHY hM k).1
    have hη₀ := hH.trans_le hη
    have hv₀ := hH.trans_le hv.1
    have hea : |e-E a| ≤ 1/N^2 := ha.trans (hStep hWidthE)
    have hvk : |v-η k| ≤ 1/N^2 := hk.trans (hStep hWidthη)
    have hError : 2*N*(|e-E a|+2*|v-η k|)/η k ≤ 6/H := by
      have hBound : |e-E a|+2*|v-η k| ≤ 3/N^2 := by
        exact (add_le_add hea (mul_le_mul_of_nonneg_left hvk (by norm_num))).trans_eq (by ring)
      have hTop : 2*N*(|e-E a|+2*|v-η k|) ≤ 6 := by
        calc
          _ ≤ (2*N)*(3/N^2) := mul_le_mul_of_nonneg_left hBound (by positivity)
          _ = 6*N⁻¹ := by field_simp [hN.ne']; norm_num
          _ ≤ 6 := by
            have h := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hN₁)
              (by norm_num : 0 ≤ (6 : ℝ))
            simpa only [mul_one] using h
      exact (div_le_div_of_nonneg_right hTop hη₀.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hH hη)
    have hNorm := (normalized_traceResponse_le_of_near hn u x hDiag
      (E := e) (E' := E a) hs.le hv₀ hη₀).trans (add_le_add le_rfl hError)
    have hBad := (div_lt_iff₀ (mul_pos hN hv₀)).mp hx
    have hW : 2*U+6/H ≤ W*U := by
      unfold W
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hU₁)
    refine mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨k,?_⟩⟩
    change 2*U/(N*η k) < ‖traceResolvent x (E a) (η k)-freeStieltjes u s (E a) (η k)‖
    apply (div_lt_iff₀ (mul_pos hN hη₀)).mpr
    linarith only [hNorm,hBad,hW]
  refine (measureReal_mono hSub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hCard : (M : ℝ)+1 ≤ 2*(M : ℝ) := by
    have h : 1 ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    linarith
  have hPow : (M : ℝ)^2 = N^(2*(p : ℝ)+4) := by
    change (((n^(p+2) : ℕ) : ℝ))^2 = _
    rw [Nat.cast_pow]
    change (N^(p+2))^2 = _
    rw [← pow_mul,← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h16 : 16/N^2 ≤ 1 := (div_le_one (sq_pos_of_pos hN)).2 (by
    rw [show (16 : ℝ)=(4 : ℝ)^2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hN4 2)
  calc
    _ ≤ ∑ a, ∑ k, μ.real (bad a k) := Finset.sum_le_sum fun a _ => measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : Fin (M+1), ∑ _k : Fin (M+1), 4*N^(-Q) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => hPt a k
    _ = ((M : ℝ)+1)^2*(4*N^(-Q)) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ (2*(M : ℝ))^2*(4*N^(-Q)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCard 2) (by positivity)
    _ = 16*(N^(2*(p : ℝ)+4)*N^(-Q)) := by rw [← hPow]; ring
    _ = 16*N^(-q-2 : ℝ) := by
      rw [← Real.rpow_add hN]
      congr 2
      unfold Q
      ring
    _ = N^(-q)*(16/N^2) := by
      rw [sub_eq_add_neg, Real.rpow_add hN, Real.rpow_neg hN.le (2 : ℝ),
        show N^(2 : ℝ) = N^(2 : ℕ) from Real.rpow_natCast _ _, ← one_div]
      ring
    _ ≤ N^(-q) := (mul_le_mul_of_nonneg_left h16 (by positivity)).trans_eq (mul_one _)

end LevyProbe
