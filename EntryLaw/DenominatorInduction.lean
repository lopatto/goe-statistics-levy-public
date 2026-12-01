module

public import Reduction.Ensembles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! Scalar thresholds and exponents for the denominator induction. -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

/-- The depth of the denominator induction. -/
def denominatorInductionDepth (N : ℕ) : ℕ :=
  ⌈(Real.log (Real.log N))^2⌉₊

/-- The iteration applied to a positive lower bound for a smaller minor. -/
def denominatorStep (q L x : ℝ) : ℝ := x^q * L^(-20 : ℝ)

/-- The threshold attached to a minor of cardinality u in the denominator induction. -/
def denominatorThreshold (α : ℝ) (N : ℕ) (η : ℝ) (u : ℕ) : ℝ :=
  ((denominatorStep (2/α-1) (Real.log N))^[denominatorInductionDepth N - u]) η

private theorem denominatorPower_mem_Ioo {α : ℝ} (hα : α ∈ Ioo 1 2) :
    2/α - 1 ∈ Ioo (0 : ℝ) 1 := by
  have ha : 0 < α := zero_lt_one.trans hα.1
  refine ⟨sub_pos.mpr ((lt_div_iff₀ ha).mpr (by linarith [hα.2])), ?_⟩
  have h := (div_lt_iff₀ ha).mpr (show (2 : ℝ) < 2*α by linarith [hα.1])
  linarith

@[simp] theorem denominatorThreshold_at_depth (α : ℝ) (N : ℕ) (η : ℝ) :
    denominatorThreshold α N η (denominatorInductionDepth N) = η := by
  simp [denominatorThreshold]

/-- varsigma: the backward recurrence with the prescribed final value. -/
theorem denominatorThreshold_step (α : ℝ) (N : ℕ) (η : ℝ) {u : ℕ}
    (hu : u < denominatorInductionDepth N) :
    denominatorThreshold α N η u =
      denominatorStep (2/α-1) (Real.log N) (denominatorThreshold α N η (u+1)) := by
  have h : denominatorInductionDepth N - u = (denominatorInductionDepth N - (u+1))+1 := by omega
  simp only [denominatorThreshold, h, Function.iterate_succ_apply']

private theorem iterate_denominatorStep_closed_form {q L η : ℝ} (hq : q < 1)
    (hL : 0 < L) (hη : 0 < η) (k : ℕ) :
    ((denominatorStep q L)^[k]) η =
      η^(q^k) * L^(-20 * (1-q^k)/(1-q)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, denominatorStep,
      Real.mul_rpow (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg hL.le _),
      ← Real.rpow_mul hη.le, ← Real.rpow_mul hL.le, mul_assoc, ← Real.rpow_add hL, pow_succ]
    congr 2
    field_simp [(sub_pos.mpr hq).ne']
    ring

/-- The closed form of the threshold at every stage. -/
theorem denominatorThreshold_closed_form {α η : ℝ} (hα : α ∈ Ioo 1 2)
    {N : ℕ} (hLog : 0 < Real.log N) (hη : 0 < η) (u : ℕ) :
    let q := 2/α-1
    let k := denominatorInductionDepth N - u
    denominatorThreshold α N η u =
      η^(q^k) * (Real.log N)^(-20 * (1-q^k)/(1-q)) :=
  iterate_denominatorStep_closed_form (denominatorPower_mem_Ioo hα).2 hLog hη _

private theorem denominatorStep_fixed_point {q L : ℝ} (hq : q < 1) (hL : 0 < L) :
    denominatorStep q L (L^(-20/(1-q))) = L^(-20/(1-q)) := by
  rw [denominatorStep, ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
  congr 1
  field_simp [(sub_pos.mpr hq).ne']
  ring

private theorem denominatorStep_mono {q L x y : ℝ} (hq : 0 ≤ q) (hL : 0 < L)
    (hx : 0 ≤ x) (hxy : x ≤ y) : denominatorStep q L x ≤ denominatorStep q L y :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxy hq) (Real.rpow_nonneg hL.le _)

private theorem denominatorStep_pos {q L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    0 < denominatorStep q L x :=
  mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hL _)

private theorem denominatorStep_order_fixed {q L x : ℝ} (hq : q < 1) (hL : 0 < L) (hx : 0 < x) :
    (L^(-20/(1-q)) ≤ x → denominatorStep q L x ≤ x) ∧
      (x ≤ L^(-20/(1-q)) → x ≤ denominatorStep q L x) := by
  have hq' : 0 < 1-q := sub_pos.mpr hq
  have hfp : ((L^(-20/(1-q))) : ℝ)^(1-q) = L^(-20 : ℝ) := by
    rw [← Real.rpow_mul hL.le, div_mul_cancel₀ _ hq'.ne']
  have hEq : x^q * x^(1-q) = x := by
    rw [← Real.rpow_add hx, show q+(1-q)=1 by ring, Real.rpow_one]
  constructor
  · intro h
    have hPow := Real.rpow_le_rpow (Real.rpow_nonneg hL.le _) h hq'.le
    rw [hfp] at hPow
    exact (mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hx.le _)).trans_eq hEq
  · intro h
    have hPow := Real.rpow_le_rpow hx.le h hq'.le
    rw [hfp] at hPow
    exact hEq.symm.trans_le (mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hx.le _))

private theorem iterate_denominatorStep_bounds {q L η : ℝ} (hq : q ∈ Ioo 0 1)
    (hL : 0 < L) (hη : 0 < η) (k : ℕ) :
    let x := ((denominatorStep q L)^[k]) η
    let v := L^(-20/(1-q))
    0 < x ∧ (v ≤ η → x ≤ η) ∧ (η ≤ v → η ≤ x ∧ x ≤ v) := by
  let v := L^(-20/(1-q))
  induction k with
  | zero => exact ⟨hη, fun _ => le_rfl, fun h => ⟨le_rfl,h⟩⟩
  | succ k ih =>
    let x := ((denominatorStep q L)^[k]) η
    change 0 < x ∧ (v ≤ η → x ≤ η) ∧ (η ≤ v → η ≤ x ∧ x ≤ v) at ih
    rw [Function.iterate_succ_apply']
    change 0 < denominatorStep q L x ∧ (v ≤ η → denominatorStep q L x ≤ η) ∧
      (η ≤ v → η ≤ denominatorStep q L x ∧ denominatorStep q L x ≤ v)
    refine ⟨denominatorStep_pos hL ih.1, ?_, ?_⟩
    · intro h
      exact (denominatorStep_mono hq.1.le hL ih.1.le (ih.2.1 h)).trans
        ((denominatorStep_order_fixed hq.2 hL hη).1 h)
    · intro h
      obtain ⟨hl, hu⟩ := ih.2.2 h
      exact ⟨((denominatorStep_order_fixed hq.2 hL hη).2 h).trans
          (denominatorStep_mono hq.1.le hL hη.le hl),
        (denominatorStep_mono hq.1.le hL ih.1.le hu).trans_eq (denominatorStep_fixed_point hq.2 hL)⟩

/-- In the deterministic height range every threshold is at most η. In the
remaining range every threshold is at least η and at most the fixed point. -/
theorem denominatorThreshold_bounds {α η : ℝ} (hα : α ∈ Ioo 1 2)
    {N : ℕ} (hLog : 0 < Real.log N) (hη : 0 < η) (u : ℕ) :
    let q := 2/α-1
    let v := (Real.log N)^(-20/(1-q))
    0 < denominatorThreshold α N η u ∧
      (v ≤ η → denominatorThreshold α N η u ≤ η) ∧
      (η ≤ v → η ≤ denominatorThreshold α N η u ∧ denominatorThreshold α N η u ≤ v) :=
  iterate_denominatorStep_bounds (denominatorPower_mem_Ioo hα) hLog hη _


private theorem eventually_log_nat_ge (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ Real.log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

private theorem eventually_loglog_nat_ge (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c ≤ Real.log (Real.log N) :=
  (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_ge_atTop c

/-- The geometric contraction at the chosen depth controls the starting height. -/
theorem eventually_denominator_depth_pow_mul_log_le_inv {q : ℝ} (hq : q ∈ Ioo 0 1) :
    ∀ᶠ N : ℕ in atTop, q^(denominatorInductionDepth N) * Real.log N ≤ (Real.log N)⁻¹ := by
  have hLogq : Real.log q < 0 := Real.log_neg hq.1 hq.2
  filter_upwards [eventually_log_nat_ge 2,
    eventually_loglog_nat_ge (max 0 (2/(-Real.log q)))] with N hN hJ
  let L := Real.log N
  let J := Real.log L
  let M := denominatorInductionDepth N
  have hL : 0 < L := by linarith [show 2 ≤ L from hN]
  have hJ₀ : 0 ≤ J := (le_max_left _ _).trans hJ
  have hJmul : 2 ≤ -Real.log q * J := by
    have h := (div_le_iff₀ (neg_pos.mpr hLogq)).mp ((le_max_right _ _).trans hJ)
    rwa [mul_comm] at h
  have hDepth : J^2 ≤ (M : ℝ) := Nat.le_ceil _
  have hExp : Real.log q * (M : ℝ) + J ≤ -J := by
    have h1 := mul_le_mul_of_nonpos_left hDepth hLogq.le
    have h2 := mul_le_mul_of_nonneg_right hJmul hJ₀
    nlinarith only [h1, h2]
  have hPow : q^M = Real.exp (Real.log q * (M : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_def_of_pos hq.1 _
  change q^M * L ≤ L⁻¹
  calc
    _ = Real.exp (Real.log q * (M : ℝ) + J) := by
      rw [Real.exp_add, Real.exp_log hL, hPow]
    _ ≤ Real.exp (-J) := Real.exp_le_exp.mpr hExp
    _ = _ := by rw [Real.exp_neg, Real.exp_log hL]

/-- `varsigma`: the final threshold is bounded below by the stated inverse log
power at every admissible initial height. -/
theorem eventually_denominatorThreshold_zero_ge {α ϖ : ℝ} (hα : α ∈ Ioo 1 2) (hϖ : 0 ≤ ϖ) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, 0 < η → (N : ℝ)^(-ϖ) ≤ η →
      (Real.log N)^(-25/(α-1)) ≤ denominatorThreshold α N η 0 := by
  let q := 2/α-1
  have hq : q ∈ Ioo 0 1 := denominatorPower_mem_Ioo hα
  have hα₀ : 0 < α := zero_lt_one.trans hα.1
  have hα₁ : 0 < α-1 := sub_pos.mpr hα.1
  have hQ : 0 < 1-q := sub_pos.mpr hq.2
  filter_upwards [eventually_denominator_depth_pow_mul_log_le_inv hq,
    eventually_log_nat_ge 2, eventually_log_nat_ge (2*ϖ), eventually_ge_atTop (1 : ℕ)] with N hDepth hN hN' hNat
  intro η hη hHeight
  let L := Real.log N
  let M := denominatorInductionDepth N
  have hL₂ : 2 ≤ L := hN
  have hL : 0 < L := zero_lt_two.trans_le hL₂
  have hL₁ : 1 ≤ L := one_le_two.trans hL₂
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hNat)
  have hHalf : ϖ * (q^M * L) ≤ 1/2 := by
    calc
      _ ≤ ϖ * L⁻¹ := mul_le_mul_of_nonneg_left hDepth hϖ
      _ = ϖ / L := (div_eq_mul_inv _ _).symm
      _ ≤ _ := (div_le_iff₀ hL).mpr (by linarith)
  have hExp : ((N : ℝ)^(-ϖ))^(q^M) = Real.exp (-(ϖ*(q^M*L))) := by
    rw [← Real.rpow_mul hNreal.le, Real.rpow_def_of_pos hNreal]
    congr 1
    dsimp only [L]
    ring
  have hStart : (1/2 : ℝ) ≤ η^(q^M) := by
    calc
      _ ≤ -(ϖ*(q^M*L)) + 1 := by linarith
      _ ≤ Real.exp (-(ϖ*(q^M*L))) := Real.add_one_le_exp _
      _ = _ := hExp.symm
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hNreal.le _) hHeight (pow_nonneg hq.1.le _)
  have hCoeff : 20/(1-q) = 10*α/(α-1) := by
    apply (div_eq_div_iff hQ.ne' hα₁.ne').mpr
    have h : α * (1-q) = 2*(α-1) := by
      dsimp only [q]
      field_simp [hα₀.ne']
      ring
    nlinarith only [h]
  have hPower : -(20/(α-1)) ≤ -20 * (1-q^M)/(1-q) := by
    have h1 : 20/(1-q) ≤ 20/(α-1) := by
      rw [hCoeff]
      exact div_le_div_of_nonneg_right (by linarith [hα.2]) hα₁.le
    have h2 : (-20 : ℝ) ≤ -20*(1-q^M) := by linarith [pow_nonneg hq.1.le M]
    exact (neg_le_neg h1).trans (by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right h2 hQ.le)
  have hExtra : 2 ≤ L^(5/(α-1)) := by
    calc
      _ ≤ L := hL₂
      _ = L^(1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL₁
        ((le_div_iff₀ hα₁).mpr (by linarith [hα.2]))
  have hSplit : L^(-25/(α-1)) = L^(-20/(α-1)) / L^(5/(α-1)) := by
    rw [← Real.rpow_sub hL]
    congr 1
    ring
  rw [denominatorThreshold_closed_form hα hL hη]
  change L^(-25/(α-1)) ≤ η^(q^M) * L^(-20*(1-q^M)/(1-q))
  calc
    _ = L^(-20/(α-1)) / L^(5/(α-1)) := hSplit
    _ ≤ L^(-20/(α-1)) / 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hL.le _) (by norm_num) hExtra
    _ = (1/2 : ℝ) * L^(-20/(α-1)) := by ring
    _ ≤ _ := mul_le_mul hStart
      (Real.rpow_le_rpow_of_exponent_le hL₁ (by simpa only [neg_div] using hPower))
      (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg hη.le _)


/-- The power relation used in both lower-tail estimates at a single step. -/
theorem denominatorThreshold_half_power {α η : ℝ} (hα : α ∈ Ioo 1 2)
    {N u : ℕ} (hLog : 0 < Real.log N) (hη : 0 < η) (hu : u < denominatorInductionDepth N) :
    (denominatorThreshold α N η u)^(α/2) =
      (denominatorThreshold α N η (u+1))^(1-α/2) * (Real.log N)^(-10*α) := by
  have hNext := (denominatorThreshold_bounds hα hLog hη (u+1)).1
  have hα₀ : 0 < α := zero_lt_one.trans hα.1
  rw [denominatorThreshold_step α N η hu, denominatorStep,
    Real.mul_rpow (Real.rpow_nonneg hNext.le _) (Real.rpow_nonneg hLog.le _),
    ← Real.rpow_mul hNext.le, ← Real.rpow_mul hLog.le]
  have h₁ : (2/α-1)*(α/2) = 1-α/2 := by
    field_simp [hα₀.ne']
  rw [h₁, show (-20 : ℝ)*(α/2) = -10*α by ring]

/-- `exponentestimate`: the positive Laplace error in the nontrivial height range. -/
theorem denominatorThreshold_trace_error_le {α ϖ η K trace : ℝ} (hα : α ∈ Ioo 1 2)
    (p : Cutoffs α) {N u : ℕ} (hN : 0 < N) (hLog : 0 < Real.log N) (hη : 0 < η)
    (hHeight : (N : ℝ)^(-ϖ) ≤ η)
    (hRange : η ≤ (Real.log N)^(-20/(1-(2/α-1))))
    (hu : u < denominatorInductionDepth N) (hK : 0 ≤ K) (hTrace : trace ≤ K*N) :
    (denominatorThreshold α N η u)⁻¹ * (N : ℝ)^(-1-p.ν*(2-α)) * (Real.log N)^2 * trace ≤
      K * (N : ℝ)^(-(2-α)*(p.ν-ϖ/α)) * (Real.log N)^22 := by
  let q := 2/α-1
  let L := Real.log N
  let σ := denominatorThreshold α N η u
  let low := (N : ℝ)^(-ϖ*q) * L^(-20 : ℝ)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hα₀ : 0 < α := zero_lt_one.trans hα.1
  have hL : 0 < L := hLog
  have hq : 0 < q := (denominatorPower_mem_Ioo hα).1
  have hσ : 0 < σ := (denominatorThreshold_bounds hα hLog hη u).1
  have hNext : η ≤ denominatorThreshold α N η (u+1) :=
    ((denominatorThreshold_bounds hα hLog hη (u+1)).2.2 hRange).1
  have hl₀ : 0 < low := mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hL _)
  have hl : low ≤ σ := by
    change (N : ℝ)^(-ϖ*q) * L^(-20 : ℝ) ≤ denominatorThreshold α N η u
    rw [denominatorThreshold_step α N η hu, denominatorStep, Real.rpow_mul hn.le]
    apply mul_le_mul_of_nonneg_right
    · exact Real.rpow_le_rpow (Real.rpow_nonneg hn.le _) (hHeight.trans hNext) hq.le
    · exact Real.rpow_nonneg hL.le _
  have hInv : σ⁻¹ ≤ (N : ℝ)^(ϖ*q) * L^(20 : ℝ) := by
    calc
      _ ≤ low⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hl₀ hl
      _ = _ := by
        dsimp only [low]
        rw [mul_inv_rev, ← Real.rpow_neg hn.le, ← Real.rpow_neg hL.le]
        ring_nf
  have hPow : (N : ℝ)^(ϖ*q) * (N : ℝ)^(-1-p.ν*(2-α)) * (N : ℝ) =
      (N : ℝ)^(-(2-α)*(p.ν-ϖ/α)) := by
    have hExp : ϖ*q + (-1-p.ν*(2-α)) + 1 = -(2-α)*(p.ν-ϖ/α) := by
      dsimp only [q]
      field_simp [hα₀.ne']
      ring
    calc
      _ = (N : ℝ)^(ϖ*q) * (N : ℝ)^(-1-p.ν*(2-α)) * (N : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn, ← Real.rpow_add hn, hExp]
  have hLogs : L^(20 : ℝ) * L^2 = L^22 := by
    rw [Real.rpow_ofNat, ← pow_add]
  change σ⁻¹ * (N : ℝ)^(-1-p.ν*(2-α)) * L^2 * trace ≤ _
  calc
    _ ≤ σ⁻¹ * (N : ℝ)^(-1-p.ν*(2-α)) * L^2 * (K*(N : ℝ)) :=
      mul_le_mul_of_nonneg_left hTrace (by positivity)
    _ ≤ ((N : ℝ)^(ϖ*q) * L^(20 : ℝ)) * (N : ℝ)^(-1-p.ν*(2-α)) * L^2 * (K*(N : ℝ)) := by
      gcongr
    _ = K * ((N : ℝ)^(ϖ*q) * (N : ℝ)^(-1-p.ν*(2-α)) * (N : ℝ)) * (L^(20 : ℝ) * L^2) := by ring
    _ = _ := by rw [hPow,hLogs]

/-- The height condition makes the entire scalar error tend to zero. -/
theorem tendsto_denominatorTraceExponent_zero {α ϖ : ℝ} (hα : α ∈ Ioo 1 2)
    (p : Cutoffs α) (hϖ : 0 ≤ ϖ) (hϖν : ϖ < p.ν) :
    Tendsto (fun N : ℕ => (N : ℝ)^(-(2-α)*(p.ν-ϖ/α)) * (Real.log N)^22) atTop (𝓝 0) := by
  let δ := (2-α)*(p.ν-ϖ/α)
  have hα₀ : 0 < α := zero_lt_one.trans hα.1
  have hLever : ϖ/α ≤ ϖ := (div_le_iff₀ hα₀).mpr (le_mul_of_one_le_right hϖ hα.1.le)
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hα.2) (sub_pos.mpr (hLever.trans_lt hϖν))
  have h₀ := (isLittleO_log_rpow_rpow_atTop 22 hδ).tendsto_div_nhds_zero
  refine (h₀.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards with N
  change (Real.log N)^(22 : ℝ) / (N : ℝ)^δ =
    (N : ℝ)^(-(2-α)*(p.ν-ϖ/α)) * (Real.log N)^22
  rw [Real.rpow_ofNat, div_eq_mul_inv, neg_mul]
  change _ = (N : ℝ)^(-δ) * _
  rw [Real.rpow_neg (Nat.cast_nonneg _), mul_comm]


private theorem backward_failure_recurrence {M : ℕ} {A e : ℝ}
    (hA : 1 ≤ A) (he : 0 ≤ e) (P : ℕ → ℝ) (hEnd : P M ≤ 0)
    (hStep : ∀ u < M, P u ≤ (A/2) * P (u+1) + (A/2) * e) :
    ∀ u ≤ M, P u ≤ A^(M-u+1) * e := by
  have hA₀ := zero_le_one.trans hA
  have hK (k : ℕ) (hk : k ≤ M) : P (M-k) ≤ A^(k+1) * e := by
    induction k with
    | zero =>
      simpa only [Nat.sub_zero, zero_add, pow_one] using hEnd.trans (mul_nonneg hA₀ he)
    | succ k ih =>
      have hsk : M-k.succ < M := by omega
      have hsk' : M-k.succ+1 = M-k := by omega
      have hBound := ih (by omega)
      have hAhalf : 0 ≤ A/2 := by positivity
      have hLower : e ≤ A^(k+1) * e :=
        le_mul_of_one_le_left he (one_le_pow₀ hA)
      calc
        _ ≤ (A/2) * P (M-k.succ+1) + (A/2) * e := hStep _ hsk
        _ ≤ (A/2) * (A^(k+1) * e) + (A/2) * (A^(k+1) * e) := by
          rw [hsk']
          exact add_le_add (mul_le_mul_of_nonneg_left hBound hAhalf)
            (mul_le_mul_of_nonneg_left hLower hAhalf)
        _ = _ := by rw [show k.succ+1 = (k+1)+1 by omega, pow_succ]; ring
  intro u hu
  have h := hK (M-u) (by omega)
  rwa [show M-(M-u)=u by omega] at h

/-- `lambdauestimate`: iterate the finite union recurrence with the manuscript's prefactor. -/
theorem denominatorFailure_backwards_le {N M : ℕ} {C : ℝ} (hN : 0 < N) (hC : 1 ≤ C)
    (P : ℕ → ℝ) (hP : ∀ u, 0 ≤ P u) (hEnd : P M ≤ 0)
    (hStep : ∀ u < M, P u ≤ 3 * (N : ℝ)^(u+2) * P (u+1) +
      3 * C * (N : ℝ)^(u+2) * Real.exp (-(Real.log N)^2 / C)) :
    ∀ u ≤ M, P u ≤ (3*C*(N : ℝ))^((M+2)*(M-u+1)) * Real.exp (-(Real.log N)^2 / C) := by
  let A := (3*C*(N : ℝ))^(M+2)
  let e := Real.exp (-(Real.log N)^2 / C)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hN₁ : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB : 1 ≤ 3*C := by linarith
  have hA : 1 ≤ A := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB hN₁)
  have hAhalf : 3*C*(N : ℝ)^(M+2) ≤ A/2 := by
    have hPow : 6*C ≤ (3*C)^(M+2) := by
      have hCsq := mul_le_mul_of_nonneg_right hC hC₀
      calc
        _ ≤ (3*C)^2 := by nlinarith
        _ ≤ _ := pow_le_pow_right₀ hB (by omega)
    calc
      _ = (6*C*(N : ℝ)^(M+2))/2 := by ring
      _ ≤ ((3*C)^(M+2)*(N : ℝ)^(M+2))/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPow (by positivity)) (by norm_num)
      _ = _ := by dsimp only [A]; rw [mul_pow (3*C) ((N : ℕ) : ℝ)]
  have hDom (u : ℕ) (hu : u < M) : 3*C*(N : ℝ)^(u+2) ≤ A/2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN₁ (by omega)) (by positivity)).trans hAhalf
  have hStep' (u : ℕ) (hu : u < M) : P u ≤ (A/2) * P (u+1) + (A/2) * e := by
    refine (hStep u hu).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (hP _))
      (mul_le_mul_of_nonneg_right (hDom u hu) he))
    exact (mul_le_mul_of_nonneg_right (show 3 ≤ 3*C by linarith) (by positivity)).trans (hDom u hu)
  intro u hu
  have h := backward_failure_recurrence hA he P hEnd hStep' u hu
  dsimp only [A, e] at h
  rwa [← pow_mul] at h

/-- The polylogarithmic depth absorbs the union prefactor into half of the
superpolynomial exponent. -/
theorem eventually_denominatorFailure_prefactor_le {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      let M := denominatorInductionDepth N
      (3*C*(N : ℝ))^((M+2)*(M+1)) * Real.exp (-(Real.log N)^2/C) ≤
        Real.exp (-(Real.log N)^2/(2*C)) := by
  have hc : 0 < 1/(64*C) := by positivity
  have hLittle := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) zero_lt_one).bound hc
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually hLittle, eventually_loglog_nat_ge 1,
    eventually_log_nat_ge (Real.log (3*C)), eventually_ge_atTop (1 : ℕ)] with N hSm hJ hLogC hNat
  let L := Real.log N
  let J := Real.log L
  let M := denominatorInductionDepth N
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hNat)
  have hLreal : 0 ≤ L := by
    apply Real.log_nonneg
    exact Nat.one_le_cast.mpr (Nat.succ_le_iff.mp hNat)
  have hJ₁ : 1 ≤ J := hJ
  have hS : J^4 ≤ (1/(64*C))*L := by
    have hh : ‖J^(4 : ℝ)‖ ≤ (1/(64*C))*‖L^(1 : ℝ)‖ := hSm
    rw [Real.rpow_ofNat, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hJ₁) _),
      Real.norm_of_nonneg hLreal] at hh
    exact hh
  have hM : (M : ℝ) < J^2+1 := Nat.ceil_lt_add_one (sq_nonneg J)
  have hM₂ : (M : ℝ)+2 ≤ 4*J^2 := by nlinarith [sq_nonneg (J-1)]
  have hM₁ : (M : ℝ)+1 ≤ 4*J^2 := by linarith
  have hMC : (((M+2)*(M+1) : ℕ) : ℝ) ≤ 16*J^4 := by
    push_cast
    calc
      _ ≤ (4*J^2)*(4*J^2) := mul_le_mul hM₂ hM₁ (by positivity) (by positivity)
      _ = _ := by ring
  have hLogM : Real.log (3*C*(N : ℝ)) ≤ 2*L := by
    rw [Real.log_mul (by positivity : (3*C : ℝ) ≠ 0) hN.ne']
    linarith
  have hP : (((M+2)*(M+1) : ℕ) : ℝ) * Real.log (3*C*(N : ℝ)) ≤ L^2/(2*C) := by
    calc
      _ ≤ (((M+2)*(M+1) : ℕ) : ℝ) * (2*L) :=
        mul_le_mul_of_nonneg_left hLogM (Nat.cast_nonneg _)
      _ ≤ (16*J^4)*(2*L) := mul_le_mul_of_nonneg_right hMC (by positivity)
      _ = 32*J^4*L := by ring
      _ ≤ 32*((1/(64*C))*L)*L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS (by norm_num)) hLreal
      _ = _ := by field_simp [hC.ne']; ring
  have hBase :
      (3*C*(N : ℝ))^((M+2)*(M+1)) =
        Real.exp (((M+2)*(M+1) : ℕ) * Real.log (3*C*(N : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log (mul_pos (by positivity) hN)]
  change (3*C*(N : ℝ))^((M+2)*(M+1)) * Real.exp (-L^2/C) ≤ Real.exp (-L^2/(2*C))
  rw [hBase, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hEq : L^2/C = 2*(L^2/(2*C)) := by field_simp [hC.ne']
  simp only [neg_div, hEq]
  linarith only [hP]


/-- The number of active pivot and minor pairs at a level is at most N to the
power u plus one, as used in the finite union bound. -/
theorem card_denominator_pivot_minor_pairs_le (N u : ℕ) :
    Fintype.card {q : ({I : Finset (Fin N) // I.card = u} × Fin N) // q.2 ∉ q.1.1} ≤
      N^(u+1) := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : {q : ({I : Finset (Fin N) // I.card = u} × Fin N) // q.2 ∉ q.1.1} →
      ({I : Finset (Fin N) // I.card = u} × Fin N)) Subtype.val_injective
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin] at h
  exact h.trans (by simpa only [pow_succ] using Nat.mul_le_mul_right N (Nat.choose_le_pow N u))

/-- The scalar iteration of the denominator failure estimate at level zero. -/
theorem eventually_denominatorFailure_zero_le {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ → ℝ, (∀ u, 0 ≤ P u) →
      let M := denominatorInductionDepth N
      P M ≤ 0 →
      (∀ u < M, P u ≤ 3*(N : ℝ)^(u+2)*P (u+1) +
        3*C*(N : ℝ)^(u+2)*Real.exp (-(Real.log N)^2/C)) →
      P 0 ≤ Real.exp (-(Real.log N)^2/(2*C)) := by
  filter_upwards [eventually_denominatorFailure_prefactor_le (zero_lt_one.trans_le hC),
    eventually_ge_atTop (1 : ℕ)] with N hPref hN
  intro P hP M hEnd hStep
  have h := denominatorFailure_backwards_le (Nat.succ_le_iff.mp hN) hC P hP hEnd hStep 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at h
  exact h.trans hPref


/-- `rijalphaestimate`: convert a bound on the individual diagonal entries
into a lower affine bound on their fractional powers. -/
theorem denominator_diagonal_power_sum_lower {ι : Type*} [Fintype ι]
    {p σ : ℝ} (hp : p ∈ Ioo 0 1) (hσ : 0 < σ)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hcap : ∀ i, d i ≤ σ⁻¹) :
    σ^(1-p) * ∑ i, d i ≤ ∑ i, (d i)^p := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : d i = 0
  · simp [hi, Real.zero_rpow hp.1.ne']
  · have hDi : 0 < d i := lt_of_le_of_ne (hd i) (Ne.symm hi)
    have hMul : σ*d i ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (hcap i) hσ.le
      simpa only [mul_inv_cancel₀ hσ.ne'] using h
    have hPow : (σ*d i)^(1-p) ≤ 1 := by
      exact (Real.rpow_le_rpow (mul_nonneg hσ.le (hd i)) hMul (sub_nonneg.mpr hp.2.le)).trans_eq
        (Real.one_rpow _)
    calc
      σ^(1-p) * d i = (d i)^p * (σ*d i)^(1-p) := by
        rw [Real.mul_rpow hσ.le (hd i), mul_left_comm, ← Real.rpow_add hDi,
          show p+(1-p)=1 by ring, Real.rpow_one]
      _ ≤ (d i)^p * 1 := mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg (hd i) _)
      _ = _ := mul_one _

/-- The corresponding upper bound on the covariance power in `lambda3`. -/
theorem denominator_diagonal_power_sum_upper {ι : Type*} [Fintype ι]
    {p σ : ℝ} (hp : p ∈ Ioo 0 1) (hσ : 0 < σ)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hcap : ∀ i, d i ≤ σ⁻¹) :
    (∑ i, (d i)^(2-p)) ≤ σ^(-(1-p)) * ∑ i, d i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : d i = 0
  · rw [hi, Real.zero_rpow (by linarith [hp.2]), mul_zero]
  · have hDi : 0 < d i := lt_of_le_of_ne (hd i) (Ne.symm hi)
    have hPow : (d i)^(1-p) ≤ σ^(-(1-p)) := by
      exact (Real.rpow_le_rpow (hd i) (hcap i) (sub_nonneg.mpr hp.2.le)).trans_eq
        (by rw [Real.inv_rpow hσ.le, Real.rpow_neg hσ.le])
    calc
      _ = (d i)^(1-p) * d i := by
        conv_rhs =>
          rhs
          rw [← Real.rpow_one (d i)]
        rw [← Real.rpow_add hDi]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPow (hd i)

/-- The resulting Gaussian exponential gain, before bounding it below by a
square of the logarithm. The off-diagonal estimate uses loss 8. -/
theorem denominatorThreshold_gaussianExponent {α η loss : ℝ} (hα : α ∈ Ioo 1 2)
    {N u : ℕ} (hLog : 0 < Real.log N) (hη : 0 < η) (hu : u < denominatorInductionDepth N) :
    (denominatorThreshold α N η (u+1))^(1-α/2) /
      ((denominatorThreshold α N η u)^(α/2) * (Real.log N)^loss) =
        (Real.log N)^(10*α-loss) := by
  have hNext := (denominatorThreshold_bounds hα hLog hη (u+1)).1
  let B := (denominatorThreshold α N η (u+1))^(1-α/2)
  have hB : 0 < B := Real.rpow_pos_of_pos hNext _
  rw [denominatorThreshold_half_power hα hLog hη hu, mul_assoc, ← Real.rpow_add hLog]
  change B / (B * (Real.log N)^(-10*α+loss)) = _
  rw [div_mul_eq_div_div, div_self hB.ne', one_div, ← Real.rpow_neg hLog.le]
  congr 1
  ring

/-- The loss of eight logarithmic powers in the correlated form still leaves
at least a squared logarithm whenever the stability index exceeds one. -/
theorem log_sq_le_gaussianExponent {α loss L : ℝ} (hα : α ∈ Ioo 1 2)
    (hLoss : loss ≤ 8) (hL : 1 ≤ L) : L^2 ≤ L^(10*α-loss) := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith [hα.1])

/-- The diagonal Gaussian deviation divided by the inductive lower moment has
the simpler scale involving a single inverse power of the height. -/
theorem gaussianDeviation_div_threshold_le {p η σ L D : ℝ}
    (hp : p ∈ Ioo 0 1) (hη : 0 < η) (hσ : η ≤ σ) (hD : 0 < D) :
    L^4 / ((D*η^p) * σ^(1-p)) ≤ L^4 / (D*η) := by
  have hηpow : 0 < η^p := Real.rpow_pos_of_pos hη _
  have hEq : (D*η^p) * η^(1-p) = D*η := by
    rw [mul_assoc, ← Real.rpow_add hη, show p+(1-p)=1 by ring, Real.rpow_one]
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos hD hη)
  rw [← hEq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hη.le hσ (sub_nonneg.mpr hp.2.le)) (by positivity)

end LevyProbe
