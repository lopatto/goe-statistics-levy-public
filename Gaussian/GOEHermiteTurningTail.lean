module

public import Gaussian.GOEHermiteModifiedEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

/-! A turning-scale slab and the forbidden-region energy identity control
both one-mode Hermite square tails. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped Topology

namespace LevyProbe

/-- The Hermite derivative has integrable square. -/
theorem integrable_hermiteFunction_deriv_sq (n : ℕ) :
    Integrable (fun x => deriv (hermiteFunction n) x ^ 2) := by
  have h := ((SchwartzMap.derivCLM ℝ ℝ (hermiteSchwartzMap n)).memLp 2 volume).integrable_sq
  simpa only [SchwartzMap.derivCLM_apply, coe_hermiteSchwartzMap] using h

theorem integrable_hermiteFunction_square (n : ℕ) :
    Integrable (fun x => hermiteFunction n x ^ 2) := by
  have h := ((hermiteSchwartzMap n).memLp 2 volume).integrable_sq
  simpa only [hermiteSchwartzMap_apply] using h

private theorem integrable_hermiteFunction_mul_quadratic (n : ℕ) :
    Integrable (fun x => (x ^ 2 - (2 * (n : ℝ) + 1)) * hermiteFunction n x ^ 2) := by
  let φ := hermiteSchwartzMap n
  let X := SchwartzMap.smulLeftCLM ℝ (fun x : ℝ => x) φ
  have hX : Integrable (fun x => (x * hermiteFunction n x) ^ 2) := by
    have h := (X.memLp 2 volume).integrable_sq
    simpa only [X, φ, SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id',
      hermiteSchwartzMap_apply, smul_eq_mul] using h
  have h := hX.sub ((integrable_hermiteFunction_square n).const_mul (2 * (n : ℝ) + 1))
  convert h using 1
  funext x
  change _ = (x * hermiteFunction n x) ^ 2 - (2 * (n : ℝ) + 1) * hermiteFunction n x ^ 2
  ring

private theorem tendsto_hermiteFunction_deriv_mul_atTop (n : ℕ) :
    Tendsto (fun x => deriv (hermiteFunction n) x * hermiteFunction n x) atTop (𝓝 0) := by
  let φ := hermiteSchwartzMap n
  let D := SchwartzMap.derivCLM ℝ ℝ φ
  have hF := φ.tendsto_cocompact.mono_left atTop_le_cocompact
  have hD := D.tendsto_cocompact.mono_left atTop_le_cocompact
  simpa only [D, φ, SchwartzMap.derivCLM_apply, coe_hermiteSchwartzMap, zero_mul] using hD.mul hF

/-- Integration by parts in the forbidden region gives the exact outgoing boundary term. -/
theorem integral_hermiteFunction_energy_Ioi (n : ℕ) (b : ℝ) :
    (∫ x in Ioi b, deriv (hermiteFunction n) x ^ 2 +
      (x ^ 2 - (2 * (n : ℝ) + 1)) * hermiteFunction n x ^ 2) =
      -(deriv (hermiteFunction n) b * hermiteFunction n b) := by
  have hD (x : ℝ) : HasDerivAt (fun y => deriv (hermiteFunction n) y * hermiteFunction n y)
      (deriv (hermiteFunction n) x ^ 2 +
        (x ^ 2 - (2 * (n : ℝ) + 1)) * hermiteFunction n x ^ 2) x := by
    convert (hasDerivAt_deriv_hermiteFunction n x).mul
      (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt using 1
    ring
  have hInt := (integrable_hermiteFunction_deriv_sq n).add (integrable_hermiteFunction_mul_quadratic n)
  simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hD x)
    hInt.integrableOn (tendsto_hermiteFunction_deriv_mul_atTop n)

private def hermiteSlabEnergy (n : ℕ) (Q x : ℝ) : ℝ :=
  deriv (hermiteFunction n) x ^ 2 + Q * hermiteFunction n x ^ 2

private theorem hasDerivAt_hermiteSlabEnergy (n : ℕ) (Q x : ℝ) :
    HasDerivAt (hermiteSlabEnergy n Q)
      (2 * (Q - hermiteModePotential n x) * deriv (hermiteFunction n) x * hermiteFunction n x) x := by
  have hF := (hasDerivAt_hermiteFunction n x).differentiableAt.hasDerivAt
  have hD := hasDerivAt_deriv_hermiteFunction n x
  convert (hD.pow 2).add ((hF.pow 2).const_mul Q) using 1
  · rfl
  · norm_num [hermiteModePotential]
    ring

private theorem twice_sqrt_mul_abs_hermiteFunction_deriv_le_slabEnergy (n : ℕ) {Q : ℝ}
    (hQ : 0 ≤ Q) (x : ℝ) : 2 * Real.sqrt Q * |deriv (hermiteFunction n) x * hermiteFunction n x| ≤
      hermiteSlabEnergy n Q x := by
  let d := deriv (hermiteFunction n) x
  let f := hermiteFunction n x
  let R := Real.sqrt Q
  have h := sq_nonneg (|d| - R * |f|)
  change 2 * R * |d * f| ≤ d ^ 2 + Q * f ^ 2
  rw [abs_mul]
  have hR : R ^ 2 = Q := Real.sq_sqrt hQ
  nlinarith only [h, sq_abs d, sq_abs f, congrArg (fun t : ℝ => t * |f| ^ 2) hR,
    congrArg (fun t : ℝ => Q * t) (sq_abs f)]

private theorem hermiteSlabEnergy_le_of_abs_potential_le (n : ℕ) {Q a b : ℝ}
    (hQ : 0 ≤ Q) (hab : a ≤ b) (hPot : ∀ x ∈ Icc a b, |hermiteModePotential n x| ≤ Q) :
    hermiteSlabEnergy n Q b ≤ hermiteSlabEnergy n Q a * Real.exp (2 * Real.sqrt Q * (b - a)) := by
  let R := Real.sqrt Q
  let f (x : ℝ) := hermiteSlabEnergy n Q x * Real.exp (-(2 * R * (x - a)))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = Q := Real.sq_sqrt hQ
  have hE (x : ℝ) : HasDerivAt f
      ((2 * (Q - hermiteModePotential n x) * deriv (hermiteFunction n) x * hermiteFunction n x -
        2 * R * hermiteSlabEnergy n Q x) * Real.exp (-(2 * R * (x - a)))) x := by
    have hP := (((hasDerivAt_id x).sub_const a).const_mul (2 * R)).neg.exp
    convert (hasDerivAt_hermiteSlabEnergy n Q x).mul hP using 1
    · rfl
    · simp only [Pi.neg_apply, id_eq, mul_one]
      ring
  have hSlope (x : ℝ) (hx : x ∈ Icc a b) : deriv f x ≤ 0 := by
    obtain ⟨hLower, hUpper⟩ := abs_le.mp (hPot x hx)
    let d := deriv (hermiteFunction n) x
    let v := hermiteFunction n x
    let q := hermiteModePotential n x
    have h₁ : 2 * (Q - q) * (d * v) ≤ 4 * Q * |d * v| := by
      change -Q ≤ q at hLower
      change q ≤ Q at hUpper
      calc
        _ ≤ 2 * (Q - q) * |d * v| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith only [hUpper])
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hLower]) (abs_nonneg _)
    have h₂ : 4 * Q * |d * v| ≤ 2 * R * hermiteSlabEnergy n Q x := by
      have h := mul_le_mul_of_nonneg_left (twice_sqrt_mul_abs_hermiteFunction_deriv_le_slabEnergy n hQ x)
        (show 0 ≤ 2 * R by positivity)
      change 2 * R * (2 * R * |d * v|) ≤ 2 * R * hermiteSlabEnergy n Q x at h
      calc
        _ = 2 * R * (2 * R * |d * v|) := by rw [← hRsq]; ring
        _ ≤ _ := h
    rw [(hE x).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_nonneg _)
    change 2 * (Q - q) * d * v - 2 * R * hermiteSlabEnergy n Q x ≤ 0
    nlinarith only [h₁, h₂]
  have hAnti : AntitoneOn f (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ => (hE x).continuousAt.continuousWithinAt)
    (fun x _ => (hE x).differentiableAt.differentiableWithinAt)
    (fun x hx => hSlope x (interior_subset hx))
  have h := hAnti (show a ∈ Icc a b from ⟨le_rfl, hab⟩) (show b ∈ Icc a b from ⟨hab, le_rfl⟩) hab
  change hermiteSlabEnergy n Q b * Real.exp (-(2 * R * (b - a))) ≤
    hermiteSlabEnergy n Q a * Real.exp (-(2 * R * (a - a))) at h
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  calc
    _ = (hermiteSlabEnergy n Q b * Real.exp (-(2 * R * (b - a)))) * Real.exp (2 * R * (b - a)) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)

private theorem integral_hermiteFunction_square_Ioi_forbidden_bounds (n : ℕ) {Q b : ℝ}
    (hQ : 0 < Q) (hb : 0 ≤ b) (hForbidden : 2 * (n : ℝ) + 1 + Q ≤ b ^ 2) :
    (∫ x in Ioi b, deriv (hermiteFunction n) x ^ 2) +
      Q * (∫ x in Ioi b, hermiteFunction n x ^ 2) ≤
      hermiteSlabEnergy n Q b / (2 * Real.sqrt Q) := by
  have hD := (integrable_hermiteFunction_deriv_sq n).integrableOn (s := Ioi b)
  have hV := (integrable_hermiteFunction_mul_quadratic n).integrableOn (s := Ioi b)
  have hF := (integrable_hermiteFunction_square n).integrableOn (s := Ioi b)
  have hEnergy := integral_hermiteFunction_energy_Ioi n b
  rw [integral_add hD hV] at hEnergy
  have hPot : Q * (∫ x in Ioi b, hermiteFunction n x ^ 2) ≤
      ∫ x in Ioi b, (x ^ 2 - (2 * (n : ℝ) + 1)) * hermiteFunction n x ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hF.const_mul Q) hV measurableSet_Ioi
    intro x hx
    have h := pow_le_pow_left₀ hb hx.le 2
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [h, hForbidden]
  calc
    _ ≤ _ := add_le_add le_rfl hPot
    _ = -(deriv (hermiteFunction n) b * hermiteFunction n b) := hEnergy
    _ ≤ |deriv (hermiteFunction n) b * hermiteFunction n b| := neg_le_abs _
    _ ≤ _ := by
      apply (le_div_iff₀ (show 0 < 2 * Real.sqrt Q by positivity)).mpr
      rw [mul_comm]
      exact twice_sqrt_mul_abs_hermiteFunction_deriv_le_slabEnergy n hQ.le b

/-- The Hermite upper mode has squared mass of order `q⁻¹` beyond the
turning slab and squared derivative mass of constant order. -/
theorem exists_integral_hermiteFunction_turning_tail_le : ∃ C ≥ 0, ∀ n : ℕ, 4 ≤ n →
    let T := 2 * (n : ℝ) + 1
    let Q := T ^ (1 / 3 : ℝ)
    let a := Real.sqrt (T - Q)
    (∫ x in Ioi a, hermiteFunction n x ^ 2) ≤ C / Q ∧
      (∫ x in Ioi a, deriv (hermiteFunction n) x ^ 2) ≤ C := by
  obtain ⟨B, hB, hEnvelope⟩ := exists_hermiteFunction_turning_sq_bounds
  let K := 4 * B * Real.exp 4
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨3 * K, by positivity, ?_⟩
  intro n hn T Q a
  let b := Real.sqrt (T + Q)
  let R := Real.sqrt Q
  have hT : 8 ≤ T := by
    have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [T]
    linarith only [h]
  have hT₀ : 0 < T := (by norm_num : (0 : ℝ) < 8).trans_le hT
  have hQ : 0 < Q := Real.rpow_pos_of_pos hT₀ _
  have hCube : Q ^ 3 = T := by
    change (T ^ (1 / 3 : ℝ)) ^ 3 = T
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT₀.le]
    norm_num
  have hQ₂ : 2 ≤ Q := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h hQ.le (by decide : (3 : ℕ) ≠ 0)
    rw [hCube] at h'
    norm_num at h'
    linarith only [hT, h']
  have hQ₀ : Q ≤ T := by
    have h' : 1 ≤ Q ^ 2 := one_le_pow₀ (by linarith only [hQ₂])
    have h'' := mul_le_mul_of_nonneg_left h' hQ.le
    nlinarith only [hCube, h'']
  have hRs : 0 < R := Real.sqrt_pos.mpr hQ
  have hQsqrt : Q * R = Real.sqrt T := by
    rw [← hCube, show Q ^ 3 = Q ^ 2 * Q by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le]
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have haSq : a ^ 2 = T - Q := Real.sq_sqrt (sub_nonneg.mpr hQ₀)
  have hbSq : b ^ 2 = T + Q := Real.sq_sqrt (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith only [hQ])
  have hDist : (b - a) * R ≤ 2 := by
    have hRoot : Real.sqrt T ≤ b := Real.sqrt_le_sqrt (by linarith only [hQ])
    have hRoot' : Real.sqrt T ≤ b + a := hRoot.trans (le_add_of_nonneg_right ha)
    have hProduct : (b - a) * Real.sqrt T ≤ 2 * Q := by
      refine (mul_le_mul_of_nonneg_left hRoot' (sub_nonneg.mpr hab)).trans_eq ?_
      nlinarith only [haSq, hbSq]
    rw [← hQsqrt] at hProduct
    apply le_of_mul_le_mul_right _ hQ
    nlinarith only [hProduct]
  have hQa : hermiteModePotential n a = Q := by
    change T - a ^ 2 = Q
    linarith only [haSq]
  have hPot (x : ℝ) (hx : x ∈ Icc a b) : |hermiteModePotential n x| ≤ Q := by
    have h₁ := pow_le_pow_left₀ ha hx.1 2
    have h₂ := pow_le_pow_left₀ (ha.trans hx.1) hx.2 2
    change |T - x ^ 2| ≤ Q
    exact abs_le.mpr ⟨by linarith only [h₂, hbSq], by linarith only [h₁, haSq]⟩
  have hE : hermiteSlabEnergy n Q a ≤ 4 * B * R := by
    have hp : 0 < hermiteModePotential n a := hQa ▸ hQ
    have hTrans : a ^ 2 ≤ hermiteModePotential n a ^ 3 := by rw [hQa, haSq, hCube]; linarith only [hQ]
    obtain ⟨hf, hd⟩ := hEnvelope n a ha hp hTrans
    rw [hQa] at hf hd
    unfold hermiteSlabEnergy
    calc
      _ ≤ 3 * B * R + Q * (B / R) := add_le_add hd (mul_le_mul_of_nonneg_left hf hQ.le)
      _ = _ := by
        have hRsq : R ^ 2 = Q := Real.sq_sqrt hQ.le
        rw [← hRsq]
        field_simp [hRs.ne']
        norm_num
  have hSlab (x : ℝ) (hx : x ∈ Icc a b) : hermiteSlabEnergy n Q x ≤ K * R := by
    refine (hermiteSlabEnergy_le_of_abs_potential_le n hQ.le hx.1 (fun y hy =>
      hPot y ⟨hy.1, hy.2.trans hx.2⟩)).trans ?_
    have hExp : Real.exp (2 * R * (x - a)) ≤ Real.exp 4 := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) hRs.le
      nlinarith only [hDist, h]
    exact (mul_le_mul hE hExp (Real.exp_nonneg _) (by positivity)).trans_eq (by unfold K; ring)
  have hSlabD (x : ℝ) (hx : x ∈ Ioc a b) : deriv (hermiteFunction n) x ^ 2 ≤ K * R :=
    (le_add_of_nonneg_right (mul_nonneg hQ.le (sq_nonneg _))).trans (hSlab x ⟨hx.1.le, hx.2⟩)
  have hSlabF (x : ℝ) (hx : x ∈ Ioc a b) : hermiteFunction n x ^ 2 ≤ K / R := by
    have h := (le_add_of_nonneg_left (sq_nonneg (deriv (hermiteFunction n) x))).trans (hSlab x ⟨hx.1.le, hx.2⟩)
    change Q * hermiteFunction n x ^ 2 ≤ K * R at h
    rw [← show R ^ 2 = Q from Real.sq_sqrt hQ.le] at h
    apply (le_div_iff₀ hRs).mpr
    apply le_of_mul_le_mul_right _ hRs
    nlinarith only [h]
  have hD := integrable_hermiteFunction_deriv_sq n
  have hF := integrable_hermiteFunction_square n
  have hConst (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ioc a b) := integrableOn_const
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hIntD := setIntegral_mono_on hD.integrableOn (hConst (K * R)) measurableSet_Ioc hSlabD
  have hIntF := setIntegral_mono_on hF.integrableOn (hConst (K / R)) measurableSet_Ioc hSlabF
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab] at hIntD hIntF
  have hIntD' : (∫ x in Ioc a b, deriv (hermiteFunction n) x ^ 2) ≤ 2 * K := by
    nlinarith only [hIntD, mul_le_mul_of_nonneg_right hDist hK]
  have hIntF' : (∫ x in Ioc a b, hermiteFunction n x ^ 2) ≤ 2 * K / Q := by
    refine hIntF.trans ?_
    have hR' : R ^ 2 = Q := Real.sq_sqrt hQ.le
    have h := mul_le_mul_of_nonneg_right hDist (div_nonneg hK hQ.le)
    refine le_trans ?_ (h.trans_eq (by ring))
    rw [← hR']
    field_simp [hRs.ne']
    exact le_rfl
  have hForbid := integral_hermiteFunction_square_Ioi_forbidden_bounds n hQ hb
    (show 2 * (n : ℝ) + 1 + Q ≤ b ^ 2 from le_of_eq hbSq.symm)
  have hBound : (∫ x in Ioi b, deriv (hermiteFunction n) x ^ 2) +
      Q * (∫ x in Ioi b, hermiteFunction n x ^ 2) ≤ K / 2 := by
    refine hForbid.trans ((div_le_div_of_nonneg_right (hSlab b ⟨hab, le_rfl⟩) (by positivity)).trans_eq ?_)
    change K * R / (2 * R) = K / 2
    field_simp [hRs.ne']
  have hF₀ : 0 ≤ ∫ x in Ioi b, hermiteFunction n x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hD₀ : 0 ≤ ∫ x in Ioi b, deriv (hermiteFunction n) x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hTailD : (∫ x in Ioi b, deriv (hermiteFunction n) x ^ 2) ≤ K := by
    linarith only [hBound, hK, mul_nonneg hQ.le hF₀]
  have hTailF : (∫ x in Ioi b, hermiteFunction n x ^ 2) ≤ K / Q := by
    apply (le_div_iff₀ hQ).mpr
    linarith only [hBound, hK, hD₀]
  have hDisj : Disjoint (Ioc a b) (Ioi b) := disjoint_left.mpr fun _ hy hz => hy.2.not_gt hz
  rw [← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union hDisj measurableSet_Ioi hF.integrableOn hF.integrableOn,
    setIntegral_union hDisj measurableSet_Ioi hD.integrableOn hD.integrableOn]
  exact ⟨(add_le_add hIntF' hTailF).trans_eq (by ring), (add_le_add hIntD' hTailD).trans_eq (by ring)⟩

end LevyProbe
