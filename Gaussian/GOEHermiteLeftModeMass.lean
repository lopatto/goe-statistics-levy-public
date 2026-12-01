module

public import Gaussian.GOEHermiteModifiedEnergy
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Weighted squared Hermite mode bounds on the left of an oscillator cut. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped Topology

namespace LevyProbe

private theorem inverse_squares_integrals_Icc_le {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    (∫ x in Icc 0 a, 1 / (d + a - x) ^ 2) ≤ 1 / d ∧
      (∫ x in Icc 0 a, 1 / Real.sqrt (d + a - x) ^ 3) ≤ 2 / Real.sqrt d := by
  let s (x : ℝ) := d + a - x
  let r (x : ℝ) := Real.sqrt (s x)
  have hPos (x : ℝ) (hx : x ∈ Icc 0 a) : 0 < s x := by unfold s; linarith only [hd, hx.2]
  have hr (x : ℝ) (hx : x ∈ Icc 0 a) : 0 < r x := Real.sqrt_pos.mpr (hPos x hx)
  have hs : Continuous s := by unfold s; fun_prop
  have hR : Continuous r := Real.continuous_sqrt.comp hs
  let f (x : ℝ) := 1 / (s x) ^ 2
  let g (x : ℝ) := 1 / (r x) ^ 3
  have h₁ : ContinuousOn f (Icc 0 a) := by
    refine continuousOn_const.div (hs.pow _).continuousOn ?_
    exact fun x hx => pow_ne_zero _ (hPos x hx).ne'
  have h₂ : ContinuousOn g (Icc 0 a) := by
    refine continuousOn_const.div (hR.pow _).continuousOn ?_
    exact fun x hx => pow_ne_zero _ (hr x hx).ne'
  have hS (x : ℝ) : HasDerivAt s (-1 : ℝ) x := by
    convert (hasDerivAt_const x (d + a)).sub (hasDerivAt_id x) using 1
    · rfl
    · norm_num
  have hDf (x : ℝ) (hx : x ∈ Icc 0 a) : HasDerivAt (fun x => (s x)⁻¹) (f x) x := by
    convert (hS x).inv (hPos x hx).ne' using 1
    simp [f, one_div]
  have hDg (x : ℝ) (hx : x ∈ Icc 0 a) : HasDerivAt (fun x => 2 * (r x)⁻¹) (g x) x := by
    have h := (((hS x).sqrt (hPos x hx).ne').inv (hr x hx).ne').const_mul (2 : ℝ)
    convert h using 1
    change 1 / r x ^ 3 = 2 * (-(-1 / (2 * r x)) / r x ^ 2)
    field_simp [(hr x hx).ne']
  have hIf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hDf x (by simpa only [uIcc_of_le ha] using hx)) (h₁.intervalIntegrable_of_Icc ha)
  have hIg := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hDg x (by simpa only [uIcc_of_le ha] using hx)) (h₂.intervalIntegrable_of_Icc ha)
  simp only [s, r, add_sub_cancel_right, sub_zero] at hIf hIg
  change (∫ x in Icc 0 a, f x) ≤ _ ∧ (∫ x in Icc 0 a, g x) ≤ _
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_of_le ha, hIf, hIg, one_div, div_eq_mul_inv]
  exact ⟨sub_le_self _ (by positivity), sub_le_self _ (by positivity)⟩

/-- For the far cross-boundary kernel estimate, the left-hand square masses
keep the separation denominator on their own coordinate. -/
theorem exists_integrals_hermiteFunction_left_modeMass_le : ∃ C ≥ 0, ∀ n : ℕ, ∀ a : ℝ,
    let T := 2 * (n : ℝ) + 1
    let L := Real.sqrt T
    let g := hermiteModePotential n a
    let d := g / (8 * L)
    0 ≤ a → T ^ (1 / 3 : ℝ) ≤ g →
      (∫ x in Icc 0 a, hermiteFunction n x ^ 2 / (d + a - x) ^ 2) ≤ C * L / (g * Real.sqrt g) ∧
      (∫ x in Icc 0 a, deriv (hermiteFunction n) x ^ 2 / (d + a - x) ^ 2) ≤ C * L / Real.sqrt g := by
  obtain ⟨B, hB, hEnv⟩ := exists_hermiteFunction_turning_sq_bounds
  refine ⟨48 * B, by positivity, ?_⟩
  intro n a T L g d ha hg
  let Q := T ^ (1 / 3 : ℝ)
  let s (x : ℝ) := d + a - x
  let r (x : ℝ) := Real.sqrt (s x)
  have hT : 0 < T := by unfold T; positivity
  have hL : 0 < L := Real.sqrt_pos.mpr hT
  have hQ : 0 < Q := Real.rpow_pos_of_pos hT _
  have hg₀ : 0 < g := hQ.trans_le hg
  have hR : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg₀
  have hd : 0 < d := by unfold d; positivity
  have hQpow : Q ^ 3 = T := by
    unfold Q
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
    norm_num
  have haL : a ≤ L := by
    apply (sq_le_sq₀ ha hL.le).mp
    rw [show L ^ 2 = T from Real.sq_sqrt hT.le]
    change 0 < T - a ^ 2 at hg₀
    linarith only [hg₀]
  have hs (x : ℝ) (hx : x ∈ Icc 0 a) : 0 < s x := by unfold s; linarith only [hd, hx.2]
  have hMode (x : ℝ) (hx : x ∈ Icc 0 a) : g ≤ hermiteModePotential n x := by
    have h := pow_le_pow_left₀ hx.1 hx.2 2
    change T - a ^ 2 ≤ T - x ^ 2
    linarith only [h]
  have hModeU (x : ℝ) (hx : x ∈ Icc 0 a) : hermiteModePotential n x ≤ 8 * L * s x := by
    have hWidth : a + x ≤ 2 * L := by linarith only [hx.2, haL]
    have hProd := mul_le_mul_of_nonneg_left hWidth (sub_nonneg.mpr hx.2)
    have hdEq : 8 * L * d = g := by unfold d; field_simp [hL.ne']
    have hDiff : hermiteModePotential n x = g + (a - x) * (a + x) := by unfold g hermiteModePotential; ring
    rw [hDiff]
    unfold s
    nlinarith only [hProd, hdEq, mul_nonneg hL.le (sub_nonneg.mpr hx.2)]
  have hEnv' (x : ℝ) (hx : x ∈ Icc 0 a) := by
    have hPos := hg₀.trans_le (hMode x hx)
    have hN := pow_le_pow_left₀ hQ.le (hg.trans (hMode x hx)) 3
    rw [hQpow] at hN
    have hX : x ^ 2 ≤ T := by
      change 0 < T - x ^ 2 at hPos
      linarith only [hPos]
    exact hEnv n x hx.1 hPos (hX.trans hN)
  have hF (x : ℝ) (hx : x ∈ Icc 0 a) : hermiteFunction n x ^ 2 / (s x) ^ 2 ≤
      (B / Real.sqrt g) * (1 / (s x) ^ 2) := by
    refine (div_le_div_of_nonneg_right ((hEnv' x hx).1.trans
      (div_le_div_of_nonneg_left hB hR (Real.sqrt_le_sqrt (hMode x hx)))) (by positivity)).trans_eq ?_
    ring
  have hD (x : ℝ) (hx : x ∈ Icc 0 a) : deriv (hermiteFunction n) x ^ 2 / (s x) ^ 2 ≤
      (3 * B * Real.sqrt (8 * L)) * (1 / (r x) ^ 3) := by
    have hrx : 0 < r x := Real.sqrt_pos.mpr (hs x hx)
    have hSq : r x ^ 2 = s x := Real.sq_sqrt (hs x hx).le
    have hBound : Real.sqrt (hermiteModePotential n x) ≤ Real.sqrt (8 * L) * r x := by
      refine (Real.sqrt_le_sqrt (hModeU x hx)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity)]
    calc
      _ ≤ ((3 * B * Real.sqrt (8 * L)) * r x) / (s x) ^ 2 := div_le_div_of_nonneg_right
        ((hEnv' x hx).2.trans ((mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq (by ring)))
        (by positivity)
      _ = _ := by rw [← hSq]; field_simp [hrx.ne']
  have hS : Continuous s := by unfold s; fun_prop
  have hrC : Continuous r := Real.continuous_sqrt.comp hS
  have hpot (p : ℕ) : ContinuousOn (fun x => (1 : ℝ) / (s x) ^ p) (Icc 0 a) :=
    continuousOn_const.div (hS.pow p).continuousOn (fun x hx => pow_ne_zero _ (hs x hx).ne')
  have hrat (p : ℕ) : ContinuousOn (fun x => (1 : ℝ) / (r x) ^ p) (Icc 0 a) :=
    continuousOn_const.div (hrC.pow p).continuousOn
      (fun x hx => pow_ne_zero _ (Real.sqrt_pos.mpr (hs x hx)).ne')
  have hΦ : Continuous (hermiteFunction n) := continuous_hermiteFunction n
  have hΦ' : Continuous (deriv (hermiteFunction n)) := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_deriv_hermiteFunction n x).continuousAt
  have hFint : IntegrableOn (fun x => hermiteFunction n x ^ 2 / (s x) ^ 2) (Icc 0 a) :=
    ((hΦ.pow 2).continuousOn.div (hS.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (hs x hx).ne')).integrableOn_Icc
  have hDint : IntegrableOn (fun x => deriv (hermiteFunction n) x ^ 2 / (s x) ^ 2) (Icc 0 a) :=
    ((hΦ'.pow 2).continuousOn.div (hS.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (hs x hx).ne')).integrableOn_Icc
  have hFI := setIntegral_mono_on hFint ((hpot 2).integrableOn_Icc.const_mul (B / Real.sqrt g)) measurableSet_Icc hF
  have hDI := setIntegral_mono_on hDint ((hrat 3).integrableOn_Icc.const_mul (3 * B * Real.sqrt (8 * L)))
    measurableSet_Icc hD
  rw [integral_const_mul] at hFI hDI
  obtain ⟨hI₁, hI₂⟩ := inverse_squares_integrals_Icc_le ha hd
  have hOne : (∫ x in Icc 0 a, 1 / (s x) ^ 2) ≤ 1 / d := hI₁
  have hTwo : (∫ x in Icc 0 a, 1 / (r x) ^ 3) ≤ 2 / Real.sqrt d := hI₂
  refine ⟨hFI.trans ?_, hDI.trans ?_⟩
  · calc
      _ ≤ (B / Real.sqrt g) * (1 / d) := mul_le_mul_of_nonneg_left hOne (by positivity)
      _ = 8 * B * L / (g * Real.sqrt g) := by unfold d; field_simp [hL.ne', hg₀.ne', hR.ne']
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [mul_nonneg hB hL.le]
  · refine (mul_le_mul_of_nonneg_left hTwo (by positivity)).trans_eq ?_
    have h8L : 0 < Real.sqrt (8 * L) := Real.sqrt_pos.mpr (by positivity)
    have hdEq : Real.sqrt d = Real.sqrt g / Real.sqrt (8 * L) := by unfold d; rw [Real.sqrt_div hg₀.le]
    rw [hdEq]
    have heq : Real.sqrt (8 * L) * Real.sqrt (8 * L) = 8 * L := Real.mul_self_sqrt (by positivity)
    field_simp [h8L.ne', hR.ne']
    nlinarith only [congrArg (fun x : ℝ => B * x) heq]

end LevyProbe
