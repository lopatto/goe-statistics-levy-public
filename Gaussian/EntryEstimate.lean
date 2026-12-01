module

public import Gaussian.CoordinateResolvent
import Gaussian.GOEFlow
import Gaussian.GOEConditioning
import Comparison.ResolventHeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real

/-! Appendix A's derivation of the entry bound from the isotropic estimate. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LevyProbe

/-- `eta0rregular`: increase a fixed input height to one, allowing a uniform
change to the regularity constant. -/
theorem regularAt_upper_one {n : ℕ} {x : UpperEntries n} {E₀ r η₀ H A : ℝ}
    (hn : 1 ≤ (n : ℝ)) (hH : 0 < H) (hη₀ : η₀ ≤ H) (hreg : RegularAt x E₀ r η₀ H A) :
    RegularAt x E₀ r η₀ 1 (A * max 1 H⁻¹) := by
  let Q := max 1 H⁻¹
  have hQ : 1 ≤ Q := le_max_left _ _
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hA := hreg.1
  have hA₀ := zero_lt_one.trans hA
  have hAQ : A ≤ A*Q := le_mul_of_one_le_right hA₀.le hQ
  refine ⟨hA.trans_le hAQ, hreg.2.1.trans (Real.rpow_le_rpow_of_exponent_le hn hAQ), ?_⟩
  intro E η h
  by_cases hη : η ≤ H
  · obtain ⟨hl, hu⟩ := hreg.2.2 E η ⟨h.1, h.2.1, h.2.2.1, hη⟩
    exact ⟨(one_div_le_one_div_of_le hA₀ hAQ).trans_lt hl, hu.trans hAQ⟩
  · have hHη : H ≤ η := (not_le.mp hη).le
    have hη₀' := h.2.1
    obtain ⟨hl, hu⟩ := hreg.2.2 E H ⟨h.1, hH, hη₀, le_rfl⟩
    obtain ⟨htraceL, htraceU⟩ := traceResolvent_im_height x E hH hHη
    have hratio : η / H ≤ Q := by
      have he := div_le_div_of_nonneg_right h.2.2.2 hH.le
      rw [one_div] at he
      exact he.trans (le_max_right _ _)
    have hinv : Q⁻¹ ≤ H / η := by
      rw [← inv_div]
      exact (inv_le_inv₀ hQ₀ (div_pos hη₀' hH)).2 hratio
    constructor
    · calc
        1 / (A*Q) = Q⁻¹ * (1/A) := by field_simp
        _ ≤ (H/η) * (1/A) := mul_le_mul_of_nonneg_right hinv (by positivity)
        _ < (H/η) * (traceResolvent x E H).im :=
          mul_lt_mul_of_pos_left hl (div_pos hH hη₀')
        _ ≤ _ := htraceL
    · calc
        _ ≤ η / H * (traceResolvent x E H).im := htraceU
        _ ≤ (η/H) * A := mul_le_mul_of_nonneg_left hu (by positivity)
        _ ≤ A*Q := by rw [mul_comm A]; exact mul_le_mul_of_nonneg_right hratio hA₀.le

private def entryLogBudget (H : ℝ) (n : ℕ) : ℝ :=
  2/H + 4 + 10*|Real.log H| + 10*Real.log n

private theorem tendsto_power_log {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => Real.rpow n (-δ) * Real.log n) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  apply h.congr
  intro n
  simp [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv, mul_comm]

private theorem eventually_entryScales {δ H γ C : ℝ} (hδ : 0 < δ)
    (hH : 0 < H) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      Real.rpow n (-δ) * C * Real.log n < 1/2 ∧
      Real.rpow n (-δ) * C < min 1 (H/2) ∧ Real.rpow n (-δ) < min H γ ∧
      Real.rpow n (-δ) * (4 * entryLogBudget H n) < 1 := by
  have hp : Tendsto (fun n : ℕ => Real.rpow n (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hl := tendsto_power_log hδ
  have hC := hp.mul_const C
  rw [zero_mul] at hC
  have hlC : Tendsto (fun n : ℕ => Real.rpow n (-δ) * C * Real.log n) atTop (𝓝 0) := by
    have h := hl.const_mul C
    rw [mul_zero] at h
    exact h.congr (fun n => by ring)
  have hb : Tendsto (fun n : ℕ => Real.rpow n (-δ) * (4 * entryLogBudget H n)) atTop (𝓝 0) := by
    have h := (hp.mul_const (4*(2/H+4+10*|Real.log H|))).add (hl.const_mul 40)
    simp only [zero_mul, mul_zero, add_zero] at h
    apply h.congr
    intro n
    unfold entryLogBudget
    ring
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hlC.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    hC.eventually (Iio_mem_nhds (lt_min zero_lt_one (half_pos hH))),
    hp.eventually (Iio_mem_nhds (lt_min hH hγ)),
    hb.eventually (Iio_mem_nhds zero_lt_one)] with n h₂ hlC hC hp hb
  exact ⟨h₂, hlC, hC, hp, hb⟩

private def isotropicFailure {n : ℕ} (x : UpperEntries n) (s E₀ r δ : ℝ)
    (q : Fin n → ℝ) : Set (UpperEntries n) :=
  {y | ∃ E η, InRectangle (Icc (E₀-r/2) (E₀+r/2)) (Real.rpow n (δ-1)) (1-r/2) E η ∧
    ‖directionalResolvent y E η q - comparisonQuadraticForm x s E η q‖ >
      Real.rpow n (2*(δ/4)) / Real.sqrt ((n : ℝ)*η) * (comparisonQuadraticForm x s E η q).im}

/-- `mestimategijestimate`: the entrywise Gaussian bound from the exact isotropic
estimate, using the deterministic subordination bound and coordinate polarization. -/
theorem gaussianEntryEstimate_of_isotropic (hiso : IsotropicGaussianLaw) : GaussianEntryEstimate := by
  intro δ D A H hδ _hδ₁ hD hA hH
  let γ := min (H/2) (1/2)
  have hγ : 0 < γ := lt_min (half_pos hH) (by norm_num)
  have hγH : γ ≤ H/2 := min_le_left _ _
  have hγ₁ : γ ≤ 1/2 := min_le_right _ _
  let A' := A * max 1 H⁻¹
  have hA' : 1 < A' := hA.trans_le (le_mul_of_one_le_right (zero_lt_one.trans hA).le (le_max_left _ _))
  have hδ' : 0 < δ/4 := by positivity
  obtain ⟨C, hC, nDet, hdet⟩ := deterministicGaussianLaw (δ/4) (1/2) A' hδ'
    (by norm_num) (by norm_num) hA'
  obtain ⟨C', hC', nIso, hiso⟩ := hiso (δ/4) (1/2) (D+3) A'
    hδ' (by norm_num) (by norm_num) (by positivity) hA'
  obtain ⟨nScales, hscale⟩ := eventually_atTop.mp
    (eventually_entryScales (C := C) hδ hH hγ)
  refine ⟨C', hC', max nScales (max nDet nIso), ?_⟩
  intro n hn hn₀ x E₀ r η₀ s B hr hr₁ hη₀ hηr hs₀ hs₁ hreg hB _hB₀ hdiag
  obtain ⟨hn₂, hsmallLog, hsmallC, hsmallA, hsmallBudget⟩ :=
    hscale n ((le_max_left _ _).trans hn)
  have hnDet := (le_max_left (b := nIso) nDet).trans ((le_max_right _ _).trans hn)
  have hnIso := (le_max_right nDet nIso).trans ((le_max_right _ _).trans hn)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hN₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let a := Real.rpow n (-δ)
  have ha : 0 < a := Real.rpow_pos_of_pos hN _
  have hη₀pos : 0 < η₀ := (Real.rpow_pos_of_pos hN _).trans_le hη₀
  have hs : 0 < s := (mul_pos (Real.rpow_pos_of_pos hN _) hη₀pos).trans hs₀
  have hsa : s ≤ a := hs₁.le.trans (mul_le_of_le_one_right ha.le hr₁)
  have hη₀s : η₀ ≤ s := by
    calc
      η₀ = 1 * η₀ := (one_mul _).symm
      _ ≤ Real.rpow n δ * η₀ := mul_le_mul_of_nonneg_right
        (Real.one_le_rpow hN₁ hδ.le) hη₀pos.le
      _ ≤ s := hs₀.le
  have hreg' := regularAt_upper_one hN₁ hH
    (hη₀s.trans (hsa.trans (hsmallA.trans_le (min_le_left _ _)).le)) hreg
  have hη₀' : Real.rpow n (δ/4-1) ≤ η₀ :=
    (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)).trans hη₀
  have hηr' : Real.rpow n (2*(δ/4)) * η₀ < r :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith))
      hη₀pos.le).trans_lt hηr
  have hs₀' : Real.rpow n (δ/4) * η₀ ≤ s :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith))
      hη₀pos.le).trans hs₀.le
  have hs₁' : s ≤ Real.rpow n (-(δ/4)) * r :=
    hs₁.le.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)) hr.le)
  let μ := gaussianFrom x s
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability x s
  let bad (ij : Fin n × Fin n) := isotropicFailure x s E₀ r δ (coordinateDirection ij.1 ij.2)
  have hbad (ij : Fin n × Fin n) :
      (μ (bad ij)).toReal ≤ C' * Real.rpow n (-(D+3)) := by
    have h := hiso n hnIso hn₀ x E₀ r η₀ s (coordinateDirection ij.1 ij.2)
      (sum_sq_coordinateDirection ij.1 ij.2) hr hr₁ hη₀' hηr' hreg' hs₀' hs₁'
    have hr' : (1-(1/2 : ℝ))*r = r/2 := by ring
    have hexp : 4*(δ/4)-1 = δ-1 := by ring
    have htop : (1/2 : ℝ)*r = r/2 := by ring
    simpa only [μ, bad, isotropicFailure, directionalResolvent, hr', hexp, htop] using h
  have hentry {y : UpperEntries n} (hy : y ∉ ⋃ ij, bad ij)
      (E η : ℝ) (i j : Fin n)
      (hout : InRectangle (Icc (E₀-r/2) (E₀+r/2)) (Real.rpow n (δ-1)) (H-r/2) E η) :
      ‖resolventEntry y i j E η‖ ≤ Real.rpow n δ * B := by
    by_cases hlow : η ≤ γ
    · have hout' : InRectangle (Icc (E₀-(1-1/2)*r) (E₀+(1-1/2)*r))
          0 (1-(1/2)*r) E η := by
        have heq : (1-1/2)*r = r/2 := by ring
        rw [heq]
        exact ⟨hout.1, hout.2.1, hout.2.1.le, by linarith [hlow.trans hγ₁]⟩
      have ⟨havg, himl, himu⟩ :=
        hdet n hnDet hn₀ x E₀ r η₀ s hr hr₁ hη₀' hηr' hreg' hs₀' hs₁' E η hout'
      let w := subordinatePoint x s E η
      have hnorm := (freeStieltjes_norm_le_sum_comparisonDenominator hn₀ x hs.le hout.2.1).trans havg
      have hmargin : s * ‖freeStieltjes x s E η‖ ≤ r/2 := by
        calc
          _ ≤ a*r * (C * Real.log n) := mul_le_mul hs₁.le hnorm (norm_nonneg _)
            (mul_nonneg ha.le hr.le)
          _ = (a * C * Real.log n) * r := by ring
          _ ≤ (1/2) * r := mul_le_mul_of_nonneg_right hsmallLog.le hr.le
          _ = _ := by ring
      have hE : w.re ∈ Icc (E₀-r) (E₀+r) := by
        have hv := Complex.abs_re_le_norm (freeStieltjes x s E η)
        have hleft := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hv) hs.le
        have hright := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hv) hs.le
        obtain ⟨hlo, hhi⟩ := hout.1
        change (subordinatePoint x s E η).re ∈ Icc _ _
        rw [subordinatePoint_re]
        simp only [mem_Icc, mul_neg] at *
        exact ⟨by linarith, by linarith⟩
      have ha_inv : a⁻¹ = Real.rpow n δ := by simp [a, Real.rpow_neg hN.le]
      have hη₀w : η₀ ≤ w.im := by
        have hCscale : C ≤ Real.rpow n δ := by
          rw [← ha_inv, ← one_div, le_div_iff₀ ha]
          simpa only [mul_comm] using (hsmallC.trans_le (min_le_left _ _)).le
        have hCη : C * η₀ ≤ s :=
          (mul_le_mul_of_nonneg_right hCscale hη₀pos.le).trans hs₀.le
        have hsC : η₀ ≤ s/C := (le_div_iff₀ hC).2 (by simpa [mul_comm] using hCη)
        change η₀ ≤ (subordinatePoint x s E η).im
        rw [subordinatePoint_im]
        exact (hsC.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left himl hs.le)).trans
          (le_add_of_nonneg_left hout.2.1.le)
      have hwH : w.im ≤ H := by
        have hsC : s*C ≤ H/2 := (mul_le_mul_of_nonneg_right hsa hC.le).trans
          (hsmallC.trans_le (min_le_right _ _)).le
        change (subordinatePoint x s E η).im ≤ H
        rw [subordinatePoint_im]
        linarith [mul_le_mul_of_nonneg_left himu hs.le, hlow.trans hγH]
      have hlowN : (n : ℝ)⁻¹ ≤ w.im := by
        rw [← Real.rpow_neg_one]
        exact (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith : -1 ≤ δ-1)).trans
          (hη₀.trans hη₀w)
      have hwpos := hη₀pos.trans_le hη₀w
      have hlog : Real.log (H/w.im) ≤ |Real.log H| + Real.log n := by
        calc
          _ ≤ Real.log (H * n) := by
            apply Real.log_le_log (div_pos hH hwpos)
            rw [div_eq_mul_inv]
            apply mul_le_mul_of_nonneg_left _ hH.le
            simpa only [inv_inv] using (inv_le_inv₀ hwpos (inv_pos.mpr hN)).2 hlowN
          _ = Real.log H + Real.log n := Real.log_mul hH.ne' hN.ne'
          _ ≤ _ := add_le_add (le_abs_self (Real.log H)) le_rfl
      have hcoefficient : Real.rpow n (2*(δ/4)) / Real.sqrt ((n : ℝ)*η) ≤ 1 := by
        have hscale : Real.rpow n δ ≤ (n : ℝ)*η := by
          have h := mul_le_mul_of_nonneg_left hout.2.2.1 hN.le
          change (n : ℝ) * ((n : ℝ) ^ (δ-1)) ≤ (n : ℝ) * η at h
          rw [Real.rpow_sub_one hN.ne', mul_comm, div_mul_cancel₀ _ hN.ne'] at h
          change (n : ℝ) ^ δ ≤ (n : ℝ) * η
          exact h
        have hsqrt : Real.rpow n (2*(δ/4)) = Real.sqrt (Real.rpow n δ) := by
          rw [Real.sqrt_eq_rpow]
          change (n : ℝ) ^ (2*(δ/4)) = ((n : ℝ) ^ δ) ^ (1/2 : ℝ)
          rw [← Real.rpow_mul hN.le]
          congr 1
          ring
        rw [hsqrt, div_le_one (Real.sqrt_pos.2 (mul_pos hN hout.2.1))]
        exact Real.sqrt_le_sqrt hscale
      have hform (i j : Fin n) :
          ‖directionalResolvent y E η (coordinateDirection i j)‖ ≤ 2 * (B * entryLogBudget H n) := by
        let Q := comparisonQuadraticForm x s E η (coordinateDirection i j)
        have hQ : ‖Q‖ ≤ B * entryLogBudget H n := by
          have h := norm_comparisonQuadraticForm_coordinateDirection x s E η H B hwpos hwH
            (fun v hv l => hdiag w.re v l ⟨hE, hwpos.trans_le hv.1, hη₀w.trans hv.1, hv.2⟩) i j
          refine h.trans ?_
          unfold entryLogBudget
          nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 10*B by positivity),
            mul_le_mul_of_nonneg_right hB.le (show 0 ≤ 2/H by positivity)]
        have hcompare : ‖directionalResolvent y E η (coordinateDirection i j) - Q‖ ≤
            Real.rpow n (2*(δ/4)) / Real.sqrt ((n : ℝ)*η) * Q.im := by
          apply le_of_not_gt
          intro hh
          apply hy
          exact mem_iUnion.2 ⟨(i,j), E, η,
            ⟨hout.1, hout.2.1, hout.2.2.1, by linarith [hlow.trans hγ₁]⟩, hh⟩
        have hfactor : 0 ≤ Real.rpow n (2*(δ/4)) / Real.sqrt ((n : ℝ)*η) :=
          div_nonneg (Real.rpow_nonneg hN.le _) (Real.sqrt_nonneg _)
        calc
          _ ≤ ‖directionalResolvent y E η (coordinateDirection i j) - Q‖ + ‖Q‖ := by
            simpa only [sub_add_cancel] using norm_add_le
              (directionalResolvent y E η (coordinateDirection i j) - Q) Q
          _ ≤ ‖Q‖ + ‖Q‖ := add_le_add
            (hcompare.trans ((mul_le_mul_of_nonneg_left (Complex.im_le_norm Q) hfactor).trans
              (mul_le_of_le_one_left (norm_nonneg _) hcoefficient))) le_rfl
          _ ≤ _ := by linarith only [hQ]
      have hBudget : 4 * entryLogBudget H n ≤ Real.rpow n δ := by
        rw [← ha_inv, ← one_div, le_div_iff₀ ha]
        simpa only [mul_comm] using hsmallBudget.le
      have hfinal : 4 * (B * entryLogBudget H n) ≤ Real.rpow n δ * B := by
        nlinarith only [mul_le_mul_of_nonneg_right hBudget ((zero_lt_one.trans hB).le)]
      have hd (j : Fin n) : ‖resolventEntry y j j E η‖ ≤ 2 * (B * entryLogBudget H n) := by
        simpa [directionalResolvent_coordinateDirection] using hform j j
      by_cases hij : i = j
      · subst j
        have hb : 0 ≤ B * entryLogBudget H n := by
          linarith only [hd i, norm_nonneg (resolventEntry y i i E η)]
        exact (hd i).trans (by linarith only [hb, hfinal])
      · have hsimp : resolventEntry y i j E η = directionalResolvent y E η (coordinateDirection i j) -
            (resolventEntry y i i E η + resolventEntry y j j E η) / 2 := by
          rw [directionalResolvent_coordinateDirection, ite_eq_right hij, add_sub_cancel_right]
        rw [hsimp]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have hdiag := (norm_add_le (resolventEntry y i i E η) (resolventEntry y j j E η)).trans
          (add_le_add (hd i) (hd j))
        linarith only [hform i j, hdiag, hfinal]
    · have hη := lt_of_not_ge hlow
      have hg : γ⁻¹ ≤ Real.rpow n δ := by
        have hh : a < γ := hsmallA.trans_le (min_le_right _ _)
        have ha_inv : a⁻¹ = Real.rpow n δ := by simp [a, Real.rpow_neg hN.le]
        rw [← ha_inv]
        exact (inv_le_inv₀ hγ ha).2 hh.le
      calc
        _ ≤ η⁻¹ := norm_resolventEntry_le_inv_height y i j E hout.2.1
        _ ≤ γ⁻¹ := (inv_le_inv₀ (hγ.trans hη) hγ).2 hη.le
        _ ≤ Real.rpow n δ := hg
        _ ≤ _ := le_mul_of_one_le_right (Real.rpow_nonneg hN.le _) hB.le
  have hsubset : {y | ∃ E η i j,
      InRectangle (Icc (E₀-r/2) (E₀+r/2)) (Real.rpow n (δ-1)) (H-r/2) E η ∧
      ‖resolventEntry y i j E η‖ > Real.rpow n δ * B} ⊆ ⋃ ij, bad ij := by
    rintro y ⟨E, η, i, j, hout, hbad⟩
    by_contra hy
    exact (not_lt_of_ge (hentry hy E η i j hout)) hbad
  change (μ _).toReal ≤ _
  calc
    _ ≤ (μ (⋃ ij, bad ij)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsubset)
    _ ≤ ∑ ij, (μ (bad ij)).toReal := measureReal_iUnion_fintype_le (μ := μ) bad
    _ ≤ ∑ _ij : Fin n × Fin n, C' * Real.rpow n (-(D+3)) := Finset.sum_le_sum (fun ij _ => hbad ij)
    _ = C' * Real.rpow n (2-(D+3)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      change ((n : ℝ) * (n : ℝ)) * (C' * ((n : ℝ) ^ (-(D+3)))) =
        C' * ((n : ℝ) ^ (2-(D+3)))
      rw [Real.rpow_sub hN, div_eq_mul_inv, Real.rpow_neg hN.le, Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only)) hC'.le

end LevyProbe
