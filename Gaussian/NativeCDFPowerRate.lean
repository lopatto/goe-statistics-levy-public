module

public import Gaussian.NativeAbsoluteCDFProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Gaussian.GOEConditioning

/-! Absorbing the explicit CDF error into an arbitrary microscopic power. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The explicit cumulative error is dominated by any larger microscopic
power. The large-height cutoff can be any integer power that exceeds the
polynomial spectral support bound by at least two. -/
theorem eventually_nativeAbsoluteCDF_error_le_rpow
    {H A L U C σ ε : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hC : 0 ≤ C) (hσ : 0 < σ) (hσε : σ < ε)
    (p : ℕ) (hpA : A+2 ≤ (p : ℝ)) (hp4 : 4 ≤ (p : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      let N := (n : ℝ)
      let η := N^(σ-1)
      let B := L*N^σ/N
      let D := U*N^σ/N
      let Y := N^p
      let R := N^A+N^2+1
      4*η*(A+B/η)+3*(B/Real.pi)*Real.log (H/η)+4*η*(C*Real.log N)/Real.pi+
        ((D/Real.pi)*Real.log (Y/H)+(2*R+Real.sqrt s)/(Real.pi*Y)+s/(2*Real.pi*Y^2)) ≤
        N^(ε-1) := by
  let Q := 4*(A+L)+3*L/Real.pi+4*C/Real.pi+U*((p : ℝ)-Real.log H)/Real.pi+8/Real.pi
  have hlogH : Real.log H ≤ 0 := Real.log_nonpos hH.le hH₁
  have hPlogH : 0 ≤ (p : ℝ)-Real.log H := sub_nonneg.mpr (hlogH.trans (Nat.cast_nonneg p))
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hQ₁ : 0 < Q+1 := add_pos_of_nonneg_of_pos hQ one_pos
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogSmall : ∀ᶠ n : ℕ in atTop, Q*Real.log n ≤ (n : ℝ)^(ε-σ) := by
    have h := hCast.eventually ((isLittleO_log_rpow_atTop (sub_pos.mpr hσε)).bound
      (inv_pos.mpr hQ₁))
    refine h.mono fun n hn => ?_
    have h' : |Real.log n| ≤ (Q+1)⁻¹*(n : ℝ)^(ε-σ) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hn
    calc
      _ ≤ Q*|Real.log n| := mul_le_mul_of_nonneg_left (le_abs_self _) hQ
      _ ≤ (Q+1)*|Real.log n| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ ≤ (Q+1)*((Q+1)⁻¹*(n : ℝ)^(ε-σ)) := mul_le_mul_of_nonneg_left h' hQ₁.le
      _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hQ₁.ne',one_mul]
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop (1 : ℝ),hLogSmall]
    with n hn hLog hSmall
  intro s hs N η B D Y R
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hη : 0 < η := Real.rpow_pos_of_pos hN _
  have hY₁ : 1 ≤ Y := one_le_pow₀ hN₁
  have hY : 0 < Y := zero_lt_one.trans_le hY₁
  have hB : B = L*η := by
    unfold B η
    rw [Real.rpow_sub hN,Real.rpow_one,mul_div_assoc]
  have hD : D = U*η := by
    unfold D η
    rw [Real.rpow_sub hN,Real.rpow_one,mul_div_assoc]
  have hlogN : 1 ≤ Real.log N := hLog
  have hlogN₀ : 0 ≤ Real.log N := zero_le_one.trans hlogN
  have hlogLo : Real.log (H/η) ≤ Real.log N := by
    unfold η
    rw [Real.log_div hH.ne' (Real.rpow_pos_of_pos hN _).ne',Real.log_rpow hN]
    calc
      _ ≤ 0-(σ-1)*Real.log N := sub_le_sub_right hlogH _
      _ = Real.log N-σ*Real.log N := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg hσ.le hlogN₀)
  have hlogHi : Real.log (Y/H) ≤ ((p : ℝ)-Real.log H)*Real.log N := by
    unfold Y
    rw [Real.log_div (pow_pos hN _).ne' hH.ne',← Real.rpow_natCast,Real.log_rpow hN]
    have h := mul_le_mul_of_nonneg_left hlogN (neg_nonneg.mpr hlogH)
    calc
      _ = (p : ℝ)*Real.log N+(-Real.log H) := by ring
      _ ≤ (p : ℝ)*Real.log N+(-Real.log H)*Real.log N :=
        add_le_add le_rfl (by simpa only [mul_one] using h)
      _ = _ := by ring
  have hratio {a : ℝ} (ha : a+2 ≤ (p : ℝ)) : N^a/Y ≤ 1/N^2 := by
    unfold Y
    rw [← Real.rpow_natCast,← Real.rpow_sub hN]
    calc
      _ ≤ N^(-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
      _ = _ := by rw [Real.rpow_neg hN.le,Real.rpow_two,one_div]
  have hA' := hratio hpA
  have h₂ : N^2/Y ≤ 1/N^2 := by
    simpa only [Real.rpow_two] using hratio (a := 2) (by linarith only [hp4])
  have hOne : 1/Y ≤ 1/N^2 := by
    simpa only [Real.rpow_zero] using hratio (a := 0) (by linarith only [hp4])
  have hR' : R/Y ≤ 3/N^2 := by
    unfold R
    rw [add_div,add_div]
    exact (add_le_add (add_le_add hA' h₂) hOne).trans_eq (by ring)
  have hS : Real.sqrt s/Y ≤ 1/N^2 :=
    (div_le_div_of_nonneg_right (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs.2) hY.le).trans hOne
  have hYsq : Y ≤ Y^2 := by
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hY₁ hY.le
  have hOneSq : 1/Y^2 ≤ 1/N^2 := (div_le_div_of_nonneg_left zero_le_one hY hYsq).trans hOne
  have hSsq : s/Y^2 ≤ 1/N^2 :=
    (div_le_div_of_nonneg_right hs.2 (sq_nonneg _)).trans hOneSq
  have hηlarge : 1/N^2 ≤ η := by
    rw [one_div,← Real.rpow_two,← Real.rpow_neg hN.le]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hσ])
  have hηLog : η ≤ η*Real.log N := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlogN hη.le
  have hAnchor : (2*R+Real.sqrt s)/(Real.pi*Y)+s/(2*Real.pi*Y^2) ≤
      (8/Real.pi)*(η*Real.log N) := by
    calc
      _ = (2*(R/Y)+Real.sqrt s/Y)/Real.pi+(s/Y^2)/(2*Real.pi) := by ring
      _ ≤ (2*(3/N^2)+1/N^2)/Real.pi+(1/N^2)/(2*Real.pi) :=
        add_le_add (div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hR' (by norm_num)) hS) Real.pi_pos.le)
          (div_le_div_of_nonneg_right hSsq (by positivity))
      _ = (15/2/Real.pi)*(1/N^2) := by ring
      _ ≤ (8/Real.pi)*(1/N^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hηlarge.trans hηLog) (by positivity)
  rw [hB,hD,mul_div_cancel_right₀ _ hη.ne']
  calc
    _ = 4*(A+L)*η+3*(L/Real.pi)*η*Real.log (H/η)+4*C/Real.pi*(η*Real.log N)+
        (U/Real.pi*η*Real.log (Y/H)+((2*R+Real.sqrt s)/(Real.pi*Y)+s/(2*Real.pi*Y^2))) := by ring
    _ ≤ 4*(A+L)*(η*Real.log N)+3*(L/Real.pi)*η*Real.log N+4*C/Real.pi*(η*Real.log N)+
        (U/Real.pi*η*(((p : ℝ)-Real.log H)*Real.log N)+(8/Real.pi)*(η*Real.log N)) :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hηLog (by positivity))
        (mul_le_mul_of_nonneg_left hlogLo (by positivity))) le_rfl)
        (add_le_add (mul_le_mul_of_nonneg_left hlogHi (by positivity)) hAnchor)
    _ = η*(Q*Real.log N) := by unfold Q; ring
    _ ≤ η*N^(ε-σ) := mul_le_mul_of_nonneg_left hSmall hη.le
    _ = _ := by
      unfold η
      rw [← Real.rpow_add hN]
      congr 1
      ring

/-- At any fixed permitted time in the centered native ensemble, the
absolute CDF error is below every prescribed microscopic power throughout
the centered half-window, with arbitrary polynomial failure probability. -/
theorem eventually_gaussianFrom_centered_native_absolute_cdf_le_rpow
    {δ A ε q : ℝ} (hδ : 0 < δ) (hA : 1 < A) (hε : 0 < ε) (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries n) (r η₀ s : ℝ),
      0 < r → r ≤ 1 → Real.rpow n (δ-1) ≤ η₀ →
      Real.rpow n (2*δ)*η₀ < r → RegularAt u 0 r η₀ 1 A →
      Real.rpow n δ*η₀ ≤ s → s ≤ Real.rpow n (-δ)*r →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) →
      (gaussianFrom u s).real {x | ∃ E ∈ Icc (-r/2) (r/2),
        (n : ℝ)^(ε-1) < |empiricalSpectralCDF (ascendingGOEEigenvalue x) E -
          (∫ t in Iic E, freeDensity u s t)|} ≤ (n : ℝ)^(-q) := by
  let σ := min (min (ε/2) δ) (1/2)
  let δ' := σ/4
  let H := 1/(16*A^2)
  have hσ : 0 < σ := lt_min (lt_min (half_pos hε) hδ) (by norm_num)
  have hσε : σ < ε := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hσδ : σ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ' : 0 < δ' := by unfold δ'; positivity
  have hδ'₄ : δ' < 1/4 := by
    have h : σ ≤ 1/2 := min_le_right _ _
    unfold δ'
    linarith only [h]
  have hδ'δ : δ' ≤ δ := by unfold δ'; linarith only [hσδ,hδ]
  have hH : 0 < H := by unfold H; positivity
  have hH₁ : H ≤ 1 := by
    unfold H
    apply (div_le_iff₀ (by positivity : 0 < 16*A^2)).2
    nlinarith only [hA,sq_nonneg (A-1)]
  obtain ⟨p,hp⟩ := exists_nat_ge (max (A+2) 4)
  obtain ⟨L,hL,U,hU,C,hC,hAbs⟩ := eventually_gaussianFrom_centered_native_absolute_cdf_arbitraryPowerTail
    hδ' hδ'₄ hA hσ hq p
  have hRpow := eventually_nativeAbsoluteCDF_error_le_rpow hH hH₁
    (zero_le_one.trans hA.le) hL.le hU.le hC.le hσ hσε p
    ((le_max_left _ _).trans hp) ((le_max_right _ _).trans hp)
  filter_upwards [eventually_ge_atTop (1 : ℕ),hAbs,hRpow] with n hn hAbs hRpow
  intro u r η₀ s hr hr₁ hη₀ hscale hreg hs₀ hs₁ hDiag
  let N := (n : ℝ)
  let _ : IsProbabilityMeasure (gaussianFrom u s) := gaussianFrom_probability u s
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hη₀pos := (Real.rpow_pos_of_pos hN _).trans_le hη₀
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hη₀pos).trans_le hs₀
  have hsHi : s ≤ 1 := by
    have hpow : N^(-δ) ≤ 1 := by
      rw [← Real.rpow_zero N]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (neg_nonpos.mpr hδ.le)
    have hs₁N : s ≤ N^(-δ)*r := hs₁
    exact hs₁N.trans (by simpa only [one_mul] using mul_le_mul hpow hr₁ hr.le zero_le_one)
  have hη₀' : N^(δ'-1) ≤ η₀ :=
    (Real.rpow_le_rpow_of_exponent_le hN₁ (sub_le_sub_right hδ'δ _)).trans hη₀
  have hscale' : N^(2*δ')*η₀ < r :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁
      (mul_le_mul_of_nonneg_left hδ'δ (by norm_num))) hη₀pos.le).trans_lt hscale
  have hs₀' : N^δ'*η₀ ≤ s := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hN₁ hδ'δ) hη₀pos.le).trans hs₀
  have hs₁' : s ≤ N^(-δ')*r := hs₁.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hN₁ (neg_le_neg hδ'δ)) hr.le)
  have hT := hAbs u r η₀ s hr hr₁ hη₀' hscale' hreg hs₀' hs₁' hDiag
  have hE := hRpow s ⟨hs.le,hsHi⟩
  have hσeq : 4*δ'-1 = σ-1 := by unfold δ'; ring
  refine (measureReal_mono ?_).trans hT
  rintro x ⟨E,hEwin,hx⟩
  refine ⟨E,hEwin,?_⟩
  simpa only [hσeq] using hE.trans_lt hx

end LevyProbe
