module

public import Gaussian.GOEHermiteTurningTail
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Right-of-cut mode masses in the oscillatory region, including the turning tail. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped Topology

namespace LevyProbe

private theorem hasDerivAt_modePotential_for_mass (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteModePotential n) (-2 * x) x := by
  convert (hasDerivAt_const x (2 * (n : ℝ) + 1)).sub ((hasDerivAt_id x).pow 2) using 1
  · rfl
  · norm_num

private theorem hasDerivAt_sqrt_modePotential_for_mass {n : ℕ} {x : ℝ} (hq : 0 < hermiteModePotential n x) :
    HasDerivAt (fun y => Real.sqrt (hermiteModePotential n y))
      (-(x / Real.sqrt (hermiteModePotential n x))) x := by
  have h := (hasDerivAt_modePotential_for_mass n x).sqrt hq.ne'
  convert h using 1
  field_simp [(Real.sqrt_pos.mpr hq).ne']

private theorem hasDerivAt_three_halves_modePotential_for_mass {n : ℕ} {x : ℝ}
    (hq : 0 < hermiteModePotential n x) :
    HasDerivAt (fun y => hermiteModePotential n y * Real.sqrt (hermiteModePotential n y))
      (-3 * x * Real.sqrt (hermiteModePotential n x)) x := by
  let q := hermiteModePotential n x
  let r := Real.sqrt q
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hR : r ^ 2 = q := Real.sq_sqrt hq.le
  convert (hasDerivAt_modePotential_for_mass n x).mul (hasDerivAt_sqrt_modePotential_for_mass hq) using 1
  change -3 * x * r = -2 * x * r + q * -(x / r)
  rw [← hR]
  field_simp [hr.ne']
  ring

private theorem integrals_hermiteMode_oscillatoryInterval_le {n : ℕ} {a b C : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hC : 0 ≤ C) (hPot : ∀ x ∈ Icc a b, 0 < hermiteModePotential n x)
    (hF : ∀ x ∈ Icc a b, hermiteFunction n x ^ 2 ≤ C / Real.sqrt (hermiteModePotential n x))
    (hD : ∀ x ∈ Icc a b, deriv (hermiteFunction n) x ^ 2 ≤ 3 * C * Real.sqrt (hermiteModePotential n x)) :
    (∫ x in Ioc a b, hermiteFunction n x ^ 2) ≤ C / a * Real.sqrt (hermiteModePotential n a) ∧
    (∫ x in Ioc a b, deriv (hermiteFunction n) x ^ 2) ≤
      C / a * (hermiteModePotential n a * Real.sqrt (hermiteModePotential n a)) := by
  let r (x : ℝ) := Real.sqrt (hermiteModePotential n x)
  let F (x : ℝ) := -(C / a) * r x
  let D (x : ℝ) := -(C / a) * (hermiteModePotential n x * r x)
  let f (x : ℝ) := C / a * (x / r x)
  let d (x : ℝ) := 3 * (C / a) * (x * r x)
  have hr : Continuous r := by unfold r hermiteModePotential; fun_prop
  have hf : ContinuousOn f (Icc a b) := by
    refine continuousOn_const.mul (continuous_id.continuousOn.div hr.continuousOn ?_)
    exact fun x hx => (Real.sqrt_pos.mpr (hPot x hx)).ne'
  have hd : Continuous d := by unfold d; fun_prop
  have hDerivF (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt F (f x) x := by
    convert (hasDerivAt_sqrt_modePotential_for_mass (hPot x hx)).const_mul (-(C / a)) using 1
    change C / a * (x / r x) = -(C / a) * -(x / r x)
    ring
  have hDerivD (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt D (d x) x := by
    convert (hasDerivAt_three_halves_modePotential_for_mass (hPot x hx)).const_mul (-(C / a)) using 1
    change 3 * (C / a) * (x * r x) = -(C / a) * (-3 * x * r x)
    ring
  have hIf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hDerivF x (by simpa only [uIcc_of_le hab] using hx))
    (hf.intervalIntegrable_of_Icc hab)
  have hId := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hDerivD x (by simpa only [uIcc_of_le hab] using hx)) (hd.intervalIntegrable a b)
  have hCdiv : 0 ≤ C / a := div_nonneg hC ha.le
  have hFpt (x : ℝ) (hx : x ∈ Ioc a b) : hermiteFunction n x ^ 2 ≤ f x := by
    have hX : 1 ≤ x / a := (one_le_div ha).mpr hx.1.le
    have hNon : 0 ≤ C / r x := div_nonneg hC (Real.sqrt_nonneg _)
    calc
      _ ≤ C / r x := hF x ⟨hx.1.le, hx.2⟩
      _ ≤ C / r x * (x / a) := le_mul_of_one_le_right hNon hX
      _ = f x := by unfold f; ring
  have hDpt (x : ℝ) (hx : x ∈ Ioc a b) : deriv (hermiteFunction n) x ^ 2 ≤ d x := by
    have hX : 1 ≤ x / a := (one_le_div ha).mpr hx.1.le
    have hNon : 0 ≤ 3 * C * r x := by unfold r; positivity
    calc
      _ ≤ 3 * C * r x := hD x ⟨hx.1.le, hx.2⟩
      _ ≤ (3 * C * r x) * (x / a) := le_mul_of_one_le_right hNon hX
      _ = d x := by unfold d; ring
  have hFint : IntegrableOn f (Ioc a b) := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hDint : IntegrableOn d (Ioc a b) := hd.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hFI := setIntegral_mono_on (integrable_hermiteFunction_square n).integrableOn hFint
    measurableSet_Ioc hFpt
  have hDI := setIntegral_mono_on (integrable_hermiteFunction_deriv_sq n).integrableOn hDint
    measurableSet_Ioc hDpt
  have hIf' : (∫ x in Ioc a b, f x) = F b - F a := by
    rw [← intervalIntegral.integral_of_le hab, hIf]
  have hId' : (∫ x in Ioc a b, d x) = D b - D a := by
    rw [← intervalIntegral.integral_of_le hab, hId]
  rw [hIf'] at hFI
  rw [hId'] at hDI
  refine ⟨hFI.trans ?_, hDI.trans ?_⟩
  · unfold F
    linarith only [mul_nonneg hCdiv (Real.sqrt_nonneg (hermiteModePotential n b))]
  · unfold D
    linarith only [mul_nonneg hCdiv (mul_nonneg (hPot b ⟨hab, le_rfl⟩).le
      (Real.sqrt_nonneg (hermiteModePotential n b)))]

/-- The squared mode and derivative masses to the right of an allowed cut
have the different turning-scale factors needed by Christoffel–Darboux. -/
theorem exists_integral_hermiteFunction_right_modeMass_le : ∃ C ≥ 0, ∀ n : ℕ, 4 ≤ n →
    ∀ a : ℝ, let T := 2 * (n : ℝ) + 1
    let Q := T ^ (1 / 3 : ℝ)
    let g := hermiteModePotential n a
    Real.sqrt T / 4 ≤ a → Q ≤ g →
      (∫ x in Ioi a, hermiteFunction n x ^ 2) ≤ C * Real.sqrt g / Real.sqrt T ∧
      (∫ x in Ioi a, deriv (hermiteFunction n) x ^ 2) ≤ C * (g * Real.sqrt g) / Real.sqrt T := by
  obtain ⟨B, hB, hLocal⟩ := exists_hermiteFunction_turning_sq_bounds
  obtain ⟨C, hC, hTail⟩ := exists_integral_hermiteFunction_turning_tail_le
  refine ⟨4 * B + C, by positivity, ?_⟩
  intro n hn a T Q g ha hg
  let L := Real.sqrt T
  let b := Real.sqrt (T - Q)
  have hT : 0 < T := by unfold T; positivity
  have hL : 0 < L := Real.sqrt_pos.mpr hT
  have ha' : 0 < a := (by positivity : 0 < L / 4).trans_le ha
  have hQ : 0 < Q := Real.rpow_pos_of_pos hT _
  have hg' : 0 < g := hQ.trans_le hg
  have hQpow : Q ^ 3 = T := by
    unfold Q
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
    norm_num
  have hQle : Q ≤ T := by change Q ≤ T - a ^ 2 at hg; nlinarith only [hg, sq_nonneg a]
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hbSq : b ^ 2 = T - Q := Real.sq_sqrt (sub_nonneg.mpr hQle)
  have hab : a ≤ b := by
    apply (sq_le_sq₀ ha'.le hb).mp
    rw [hbSq]
    change Q ≤ T - a ^ 2 at hg
    linarith only [hg]
  have hQsqrt : Q * Real.sqrt Q = L := by
    rw [show L = Real.sqrt T from rfl, ← hQpow, show Q ^ 3 = Q ^ 2 * Q by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le]
  have hPot (x : ℝ) (hx : x ∈ Icc a b) : Q ≤ hermiteModePotential n x := by
    have h := pow_le_pow_left₀ (ha'.le.trans hx.1) hx.2 2
    change Q ≤ T - x ^ 2
    linarith only [h, hbSq]
  have hEnv (x : ℝ) (hx : x ∈ Icc a b) := by
    have hPos := hQ.trans_le (hPot x hx)
    have hPow := pow_le_pow_left₀ hQ.le (hPot x hx) 3
    have hX : x ^ 2 ≤ hermiteModePotential n x ^ 3 := by
      rw [hQpow] at hPow
      have h' : x ^ 2 ≤ T := by
        change 0 < T - x ^ 2 at hPos
        linarith only [hPos]
      exact h'.trans hPow
    exact hLocal n x (ha'.le.trans hx.1) hPos hX
  obtain ⟨hiF, hiD⟩ := integrals_hermiteMode_oscillatoryInterval_le ha' hab hB
    (fun x hx => hQ.trans_le (hPot x hx)) (fun x hx => (hEnv x hx).1) (fun x hx => (hEnv x hx).2)
  obtain ⟨hT₁, hT₂⟩ := hTail n hn
  change (∫ x in Ioi b, hermiteFunction n x ^ 2) ≤ C / Q at hT₁
  change (∫ x in Ioi b, deriv (hermiteFunction n) x ^ 2) ≤ C at hT₂
  have hDiv : B / a ≤ (4 * B) / L := by
    have h := div_le_div_of_nonneg_left hB (show 0 < L / 4 by positivity) ha
    exact h.trans_eq (by ring)
  have hMassRatio : C / Q ≤ C * Real.sqrt g / L := by
    rw [le_div_iff₀ hL]
    calc
      _ = C * Real.sqrt Q := by rw [← hQsqrt]; field_simp [hQ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) hC
  have hDerivRatio : C ≤ C * (g * Real.sqrt g) / L := by
    rw [le_div_iff₀ hL, ← hQsqrt]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hg (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _) hg'.le) hC
  have hDisj : Disjoint (Ioc a b) (Ioi b) := disjoint_left.mpr fun _ hy hz => hy.2.not_gt hz
  have hF := integrable_hermiteFunction_square n
  have hD := integrable_hermiteFunction_deriv_sq n
  rw [← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union hDisj measurableSet_Ioi hF.integrableOn hF.integrableOn,
    setIntegral_union hDisj measurableSet_Ioi hD.integrableOn hD.integrableOn]
  refine ⟨(add_le_add (hiF.trans (mul_le_mul_of_nonneg_right hDiv (Real.sqrt_nonneg _)))
      (hT₁.trans hMassRatio)).trans_eq (by ring), ?_⟩
  exact (add_le_add (hiD.trans (mul_le_mul_of_nonneg_right hDiv (by positivity)))
    (hT₂.trans hDerivRatio)).trans_eq (by ring)

end LevyProbe
