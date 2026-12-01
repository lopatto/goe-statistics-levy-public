module

public import EntryLaw.DenominatorGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Gaussian lower sums and Laplace tails for the fixed-minor arguments in
Section 8. All covariance hypotheses refer to the frozen minor. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix WithLp Filter
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

namespace LevyProbe

private theorem tendsto_log_rpow_mul_inv_nat_rpow_zero (k : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ => (Real.log N)^k * (N : ℝ)^(-b)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop k hb).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards with N
  change (Real.log N)^k / (N : ℝ)^b = (Real.log N)^k * (N : ℝ)^(-b)
  rw [Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]

/-- The fixed-minor Laplace step for `sestimate`, `siestimate4` and
`stestimate`. A Gaussian lower sum of order `N (log N)⁻ᵍ` yields both the
removed and stable row lower bounds at reciprocal logarithmic scale. -/
theorem eventually_smallAlpha_quadratic_tail_of_gaussian {α κ K D g : ℝ}
    (hα : α ∈ Ioo 0 2) (hκ : 0 < κ) (_hK : 0 < K) (hD : 0 < D)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ n ≤ N,
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.PosSemidef → A.trace ≤ K*(N : ℝ) →
      let L := Real.log N
      let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) A
      γ.real {w | (∑ j, |w j|^α) < κ*(N : ℝ)*L^(-g)} ≤ D*Real.exp (-L^2/D) →
      let s := 2*Real.log 2*L^(-2*((g+2)/α))
      let removed := Measure.pi (fun _ : Fin n => (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν))))
      let stable := Measure.pi (fun _ : Fin n => law.joint.map (stableEntryValue α N))
      removed.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-L^2/C) ∧
      stable.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-L^2/C) := by
  obtain ⟨c, Er, hc, hEr, hRemoved⟩ := measureReal_removed_quadratic_small_le hα p law
  let cs := (stableScale α)^α
  have hcs : 0 < cs := Real.rpow_pos_of_pos (stableScale_pos hα) _
  let ρ := min c cs * κ
  have hρ : 0 < ρ := mul_pos (lt_min hc hcs) hκ
  let B := 2*((1+D)*Real.exp 1+2)
  let C := max B (max 4 (max D ρ⁻¹))
  have hCB : B ≤ C := le_max_left _ _
  have hC4 : 4 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCD : D ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCρ : ρ⁻¹ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC : 0 < C := zero_lt_four.trans_le hC4
  let a := (g+2)/α
  let b := p.ν*(2-α)
  have hb : 0 < b := mul_pos (p.ν_pos) (sub_pos.mpr hα.2)
  have hSmall := (tendsto_log_rpow_mul_inv_nat_rpow_zero (2*a+2) hb).const_mul (Er*K)
  rw [mul_zero] at hSmall
  refine ⟨C, hC, ?_⟩
  filter_upwards [hSmall.eventually_lt_const zero_lt_one,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4,
    eventually_ge_atTop (1 : ℕ)] with N hError hLog hN
  intro n hn A hA hTrace L γ hGaussian s removed stable
  let g₀ := κ*(N : ℝ)*L^(-g)
  let e := Real.exp (-L^2/C)
  let t := Real.sqrt (2*Real.log 2/s)
  have hN₀ : 0 < N := Nat.succ_le_iff.mp hN
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN₀
  have hL : 0 < L := zero_lt_four.trans_le hLog
  have hTwo : 0 < 2*Real.log 2 := by positivity
  have hs : 0 < s := mul_pos hTwo (Real.rpow_pos_of_pos hL _)
  have ht : t = L^a := by
    dsimp only [t, s]
    have hPos : 0 < L^(-2*((g+2)/α)) := Real.rpow_pos_of_pos hL _
    rw [div_mul_eq_div_mul_one_div, div_self hTwo.ne', one_mul, one_div,
      ← Real.rpow_neg hL.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
    congr 1
    dsimp only [a]
    ring
  have ht₂ : t^2 = L^(2*a) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num [mul_comm]
  have htα : |t|^α = L^(g+2) := by
    rw [ht, abs_of_pos (Real.rpow_pos_of_pos hL _), ← Real.rpow_mul hL.le]
    congr 1
    dsimp only [a]
    field_simp [hα.1.ne']
  have hVariance : Er*t^2*(N : ℝ)^(-1-p.ν*(2-α))*L^2*A.trace ≤ 1 := by
    calc
      _ ≤ Er*t^2*(N : ℝ)^(-1-p.ν*(2-α))*L^2*(K*(N : ℝ)) :=
        mul_le_mul_of_nonneg_left hTrace (by positivity)
      _ = (Er*K)*(L^(2*a+2)*(N : ℝ)^(-b)) := by
        rw [ht₂]
        have hPowerN : (N : ℝ)^(-1-p.ν*(2-α))*(N : ℝ) = (N : ℝ)^(-b) := by
          nth_rw 2 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNr]
          congr 1
          dsimp only [b]
          ring
        have hPowerL : L^(2*a)*L^2 = L^(2*a+2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hL]
          norm_num
        calc
          _ = (Er*K)*((L^(2*a)*L^2)*((N : ℝ)^(-1-p.ν*(2-α))*(N : ℝ))) := by ring
          _ = _ := by rw [hPowerN, hPowerL]
      _ ≤ 1 := hError.le
  have hDelay {d : ℝ} (hd : 0 < d) (hdC : d ≤ C) : Real.exp (-L^2/d) ≤ e := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div, neg_le_neg_iff] using div_le_div_of_nonneg_left (sq_nonneg L) hd hdC
  have hP := hGaussian.trans (mul_le_mul_of_nonneg_left (hDelay hD hCD) hD.le)
  have hU : 2*(N : ℝ)*Real.exp (-L^2/2) ≤ 2*e :=
    (gaussian_union_remainder_le hN₀ hLog).trans
      (mul_le_mul_of_nonneg_left (hDelay zero_lt_four hC4) (by norm_num))
  have hCost {d : ℝ} (hd : min c cs ≤ d) : Real.exp (-(d*|t|^α/(N : ℝ))*g₀) ≤ e := by
    have hρd : ρ ≤ d*κ := mul_le_mul_of_nonneg_right hd hκ.le
    have hCD' : 1/C ≤ ρ := by
      simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hρ) hCρ
    have hEval : (d*|t|^α/(N : ℝ))*g₀ = (d*κ)*L^2 := by
      rw [htα]
      dsimp only [g₀]
      have hp : L^(g+2)*L^(-g) = L^2 := by
        rw [← Real.rpow_add hL, show g+2 + -g = 2 by ring, Real.rpow_ofNat]
      calc
        _ = (d*κ)*(L^(g+2)*L^(-g)) := by field_simp [hNr.ne']
        _ = _ := by rw [hp]
    rw [show -(d*|t|^α/(N : ℝ))*g₀ = -((d*|t|^α/(N : ℝ))*g₀) by ring, hEval]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (hCD'.trans hρd) (sq_nonneg L)
    exact (neg_le_neg hh).trans_eq (by ring)
  have hR := hRemoved N n hN₀ hn hA s hs g₀
  have hS := measureReal_scaledStable_quadratic_small_le hα law hN₀ hA hs g₀
  change removed.real {x | x ⬝ᵥ A *ᵥ x < s} ≤ C*e ∧ stable.real {x | x ⬝ᵥ A *ᵥ x < s} ≤ C*e
  have hBound : 2*((e+D*e)*Real.exp 1+2*e) ≤ C*e := by
    calc
      _ = B*e := by dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCB (Real.exp_nonneg _)
  constructor
  · calc
      _ ≤ _ := hR
      _ ≤ 2*((e+D*e)*Real.exp 1+2*e) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add _ hU
        exact mul_le_mul (add_le_add (hCost (min_le_left _ _)) hP)
          (Real.exp_le_exp.mpr hVariance) (by positivity) (by positivity)
      _ ≤ _ := hBound
  · calc
      _ ≤ _ := hS
      _ ≤ 2*(e+D*e) := mul_le_mul_of_nonneg_left (add_le_add (hCost (min_le_right _ _)) hP) (by norm_num)
      _ ≤ 2*((e+D*e)*Real.exp 1+2*e) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num))).trans
          (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := hBound


/-- The `sestimate` and `siestimate4` diagonal Gaussian lower sum follows
from the fractional trace on the fixed minor. -/
theorem eventually_diagonalGaussian_smallAlpha_lower {α ϖ ε : ℝ}
    (hα : α ∈ Ioo 0 2) (hϖ : ϖ*(α/2) < 1/2) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, 0 < η →
      (N : ℝ)^(-ϖ) ≤ η → ∀ n ≤ N, ∀ d : Fin n → ℝ,
      (∀ j, 0 ≤ d j) → (∀ j, d j ≤ η⁻¹) → ε*(N : ℝ) ≤ ∑ j, (d j)^(α/2) →
      (multivariateGaussian 0 (Matrix.diagonal d)).real
        {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) < κ*(N : ℝ)} ≤
        6560*Real.exp (-(Real.log N)^2/6560) := by
  let m := ∫ y : ℝ, |y|^α ∂gaussianReal 0 1
  have hm : 0 < m := (standardGaussian_absPower_integrable_and_pos hα).2
  let κ := m*ε/2
  have hκ : 0 < κ := div_pos (mul_pos hm hε) (by norm_num)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [eventually_denominatorGaussian_scale_le 4 hϖ hκ,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℕ)] with N hScale hLog hN
  intro η hη hHeight n hn d hd hdCap hSum
  have hN₀ := Nat.succ_le_iff.mp hN
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN₀
  have hWeightedHeight : (N : ℝ)^(-(ϖ*(α/2))) ≤ η^(α/2) := by
    rw [show -(ϖ*(α/2)) = -ϖ*(α/2) by ring, Real.rpow_mul hn'.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hn'.le _) hHeight (by linarith [hα.1])
  have hΔ := hScale (η^(α/2)) (Real.rpow_pos_of_pos hη _) hWeightedHeight
  have hMean : 2*κ ≤ m*(∑ j, (d j)^(α/2))/(N : ℝ) := by
    apply (le_div_iff₀ hn').mpr
    calc
      _ = m*(ε*(N : ℝ)) := by dsimp only [κ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum hm.le
  have hG := measureReal_diagonalGaussian_absPower_small_le hα hη hN₀
    (by simpa only [Fintype.card_fin] using hn) hLog d hd hdCap
  refine ((measureReal_mono ?_).trans hG).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _))
  intro w hw
  have hW : (∑ j, |w j|^α)/(N : ℝ) < κ := (div_lt_iff₀ hn').mpr hw
  change (∑ j, |w j|^α)/(N : ℝ) < m*(∑ j, (d j)^(α/2))/(N : ℝ) -
    (Real.log N)^4/(Real.sqrt N * η^(α/2))
  exact hW.trans_le (by linarith only [hMean,hΔ])

/-- Fixed-minor estimates for both diagonal forms in Section 8. -/
theorem eventually_diagonal_smallAlpha_quadratic_tail {α ϖ ε K : ℝ}
    (hα : α ∈ Ioo 0 2) (hϖ : ϖ*(α/2) < 1/2) (hε : 0 < ε) (hK : 0 < K)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, 0 < η →
      (N : ℝ)^(-ϖ) ≤ η → ∀ n ≤ N, ∀ d : Fin n → ℝ,
      (∀ j, 0 ≤ d j) → (∀ j, d j ≤ η⁻¹) →
      ε*(N : ℝ) ≤ (∑ j, (d j)^(α/2)) → (∑ j, d j) ≤ K*(N : ℝ) →
      let L := Real.log N
      let s := 2*Real.log 2*L^(-4/α)
      let A := Matrix.diagonal d
      let removed := Measure.pi (fun _ : Fin n => (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν))))
      let stable := Measure.pi (fun _ : Fin n => law.joint.map (stableEntryValue α N))
      removed.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-L^2/C) ∧
      stable.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-L^2/C) := by
  obtain ⟨κ,hκ,hDiag⟩ := eventually_diagonalGaussian_smallAlpha_lower hα hϖ hε
  obtain ⟨C,hC,hTail⟩ := eventually_smallAlpha_quadratic_tail_of_gaussian hα hκ hK
    (D := 6560) (g := 0) (by norm_num) p law
  refine ⟨C,hC,?_⟩
  filter_upwards [hDiag,hTail] with N hDiag hTail
  intro η hη hHeight n hn d hd hdCap hSum hTrace L s A removed stable
  have hA : A.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
  have hTrace' : A.trace ≤ K*(N : ℝ) := by simpa [A,Matrix.trace] using hTrace
  have hG := hDiag η hη hHeight n hn d hd hdCap hSum
  have hG' : (multivariateGaussian 0 A).real
      {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) < κ*(N : ℝ)*L^(-(0 : ℝ))} ≤
      6560*Real.exp (-L^2/6560) := by simpa only [neg_zero, Real.rpow_zero, mul_one] using hG
  have h := hTail n hn hA hTrace' hG'
  change removed.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-L^2/C) ∧
    stable.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-L^2/C)
  have hExp : -2*((0+2)/α) = -4/α := by ring
  simpa only [hExp] using h


/-- The log-height restriction ensures that the fixed-minor covariance
satisfies the concentration hypothesis in `lowersum1`. -/
theorem eventually_covariance_condition_of_ward {ϖ ε : ℝ}
    (hϖ : ϖ < 1/2) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, 0 < η → (N : ℝ)^(-ϖ) ≤ η →
      ∀ n ≤ N, (N : ℝ)/2 ≤ (n : ℝ) →
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, ε*(N : ℝ) ≤ A.trace →
      (∑ j, ∑ k, (A j k)^2) ≤ (N : ℝ)/η^2 →
      100*(Real.log n)^10*Real.sqrt ((∑ j, ∑ k, (A j k)^2)/(n : ℝ)^2) < A.trace/(n : ℝ) := by
  filter_upwards [eventually_denominatorGaussian_scale_le 10 hϖ (show 0 < ε/200 by positivity),
    eventually_ge_atTop (2 : ℕ)] with N hScale hN
  intro η hη hHeight n hn hnHalf A hTrace hWard
  let F := ∑ j, ∑ k, (A j k)^2
  let l := Real.log n
  let L := Real.log N
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le hN)
  have hn₁ : 1 ≤ (n : ℝ) := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  have hn₀ := zero_lt_one.trans_le hn₁
  have hS : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN₀
  have hl₀ : 0 ≤ l := Real.log_nonneg hn₁
  have hlL : l ≤ L := Real.log_le_log hn₀ (Nat.cast_le.mpr hn)
  have hF₀ : 0 ≤ F := by dsimp only [F]; positivity
  have hF : Real.sqrt F ≤ Real.sqrt N/η := by
    refine (Real.sqrt_le_sqrt hWard).trans_eq ?_
    rw [Real.sqrt_div hN₀.le, Real.sqrt_sq_eq_abs, abs_of_pos hη]
  change 100*l^10*Real.sqrt (F/(n : ℝ)^2) < A.trace/(n : ℝ)
  rw [Real.sqrt_div hF₀, Real.sqrt_sq_eq_abs, abs_of_pos hn₀, ← mul_div_assoc]
  apply div_lt_div_of_pos_right _ hn₀
  calc
    _ ≤ 100*L^10*(Real.sqrt N/η) := by
      have hPow := pow_le_pow_left₀ hl₀ hlL (10 : ℕ)
      have hh := mul_le_mul_of_nonneg_left hPow (show 0 ≤ (100 : ℝ) by norm_num)
      exact mul_le_mul hh hF (Real.sqrt_nonneg _) (by positivity)
    _ = 100*(L^10/(Real.sqrt N*η))*(N : ℝ) := by
      field_simp [hS.ne', hη.ne']
      rw [Real.sq_sqrt hN₀.le]
    _ ≤ ε/2*(N : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left (hScale η hη hHeight) (show 0 ≤ (100 : ℝ) by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith only [hh]) hN₀.le
    _ < _ := (mul_lt_mul_of_pos_right (show ε/2 < ε by linarith) hN₀).trans_le hTrace

/-- The `stestimate` favorable Gaussian lower sum under the frozen minor's
trace, Ward, and higher diagonal moment bounds. -/
theorem eventually_correlatedGaussian_smallAlpha_lower {α ϖ ε a B : ℝ}
    (hα : α ∈ Ioo 0 2) (ha : a ∈ Ioc 2 4) (hϖ : ϖ < 1/2) (hε : 0 < ε) (hB : 0 < B) :
    ∃ κ D : ℝ, 0 < κ ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ η : ℝ, 0 < η → (N : ℝ)^(-ϖ) ≤ η → ∀ n ≤ N, (N : ℝ)/2 ≤ (n : ℝ) →
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.PosSemidef → ε*(N : ℝ) ≤ A.trace →
      (∑ j, ∑ k, (A j k)^2) ≤ (N : ℝ)/η^2 →
      (∑ j, (A j j)^(a/2))/(n : ℝ) ≤ B →
      let g := 8*((a-α)/(a-2))/((a-α)/(2-α))
      (multivariateGaussian 0 A).real
        {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) < κ*(N : ℝ)*(Real.log N)^(-g)} ≤
        D*Real.exp (-(Real.log N)^2/D) := by
  obtain ⟨C,hC,hGauss⟩ := measureReal_gaussian_small_absPower_le hα ha
  let p := (a-α)/(a-2)
  let q := (a-α)/(2-α)
  let g := 8*(p/q)
  have hGap : 0 < a-α := by linarith [ha.1,hα.2]
  have hp : 0 < p := div_pos hGap (sub_pos.mpr ha.1)
  have hq : 0 < q := div_pos hGap (sub_pos.mpr hα.2)
  have hpq : 0 < p/q := div_pos hp hq
  let κ := ε^p/(2*C*B^(p/q))
  have hκ : 0 < κ := div_pos (Real.rpow_pos_of_pos hε _) (by positivity)
  let D := max C 8
  have hD : 0 < D := hC.trans_le (le_max_left _ _)
  refine ⟨κ,D,hκ,hD,?_⟩
  have hLog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSize := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_covariance_condition_of_ward hϖ hε,
    hLog.eventually_ge_atTop (2*Real.log 2), hSize.eventually_ge_atTop (2*Real.exp 2),
    eventually_ge_atTop (1 : ℕ)] with N hCov hLogN hSizeN hN
  intro η hη hHeight n hn hHalf A hA hTrace hWard hMoments loss
  let L := Real.log N
  let l := Real.log n
  let V := A.trace/(n : ℝ)
  let X := (∑ j, (A j j)^(a/2))/(n : ℝ)
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hn' := Nat.cast_pos.mp hn₀
  have hl₂ : 2 ≤ l := (Real.le_log_iff_exp_le hn₀).mpr
    (show Real.exp 2 ≤ (n : ℝ) by linarith [show 2*Real.exp 2 ≤ (N : ℝ) from hSizeN])
  have hlL : l ≤ L := Real.log_le_log hn₀ (Nat.cast_le.mpr hn)
  have hl₀ : 0 < l := zero_lt_two.trans_le hl₂
  have hL₀ : 0 < L := hl₀.trans_le hlL
  have hV : ε ≤ V := (le_div_iff₀ hn₀).mpr
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hε.le).trans hTrace)
  have hTrace₀ : 0 < A.trace := (mul_pos hε hN₀).trans_le hTrace
  have hX : 0 < X := by
    obtain ⟨j,hj⟩ : ∃ j : Fin n, 0 < A j j := by
      by_contra hh
      push Not at hh
      have h : A.trace ≤ 0 := Finset.sum_nonpos fun j _ => hh j
      linarith
    refine div_pos ((Real.rpow_pos_of_pos hj (a/2)).trans_le ?_) hn₀
    exact Finset.single_le_sum (f := fun j => (A j j)^(a/2))
      (fun _ _ => Real.rpow_nonneg hA.diag_nonneg _) (Finset.mem_univ _)
  have hCond := hCov η hη hHeight n hn hHalf hTrace hWard
  have hG := hGauss n hn' hl₂ hA hCond
  let H := C*(X*l^8)^(p/q)
  have hH : 0 < H := mul_pos hC (Real.rpow_pos_of_pos (mul_pos hX (pow_pos hl₀ _)) _)
  have hH' : H ≤ C*B^(p/q)*L^g := by
    calc
      _ ≤ C*(B*L^8)^(p/q) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        refine Real.rpow_le_rpow (by positivity) ?_ hpq.le
        exact mul_le_mul hMoments (pow_le_pow_left₀ hl₀.le hlL (8 : ℕ)) (by positivity) hB.le
      _ = _ := by
        rw [Real.mul_rpow hB.le (pow_nonneg hL₀.le _), ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
        norm_num [g, mul_assoc]
  have hRatio : (N : ℝ)/(n : ℝ) ≤ 2 := (div_le_iff₀ hn₀).mpr (by linarith)
  have hThreshold : (κ*(N : ℝ)*L^(-g))/(n : ℝ) ≤ V^p/H := by
    calc
      _ = κ*((N : ℝ)/(n : ℝ))*L^(-g) := by ring
      _ ≤ κ*2*L^(-g) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hκ.le) (by positivity)
      _ = ε^p/(C*B^(p/q)*L^g) := by
        dsimp only [κ]
        rw [Real.rpow_neg hL₀.le]
        field_simp [hC.ne', (Real.rpow_pos_of_pos hB (p/q)).ne', (Real.rpow_pos_of_pos hL₀ g).ne']
      _ ≤ ε^p/H := div_le_div_of_nonneg_left (Real.rpow_nonneg hε.le _) hH hH'
      _ ≤ _ := div_le_div_of_nonneg_right (Real.rpow_le_rpow hε.le hV hp.le) hH.le
  have hSub : {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) < κ*(N : ℝ)*L^(-g)} ⊆
      {w | (∑ j, |w j|^α)/(n : ℝ) ≤ V^p/H} := by
    intro w hw
    exact (div_le_div_of_nonneg_right
      (show (∑ j, |w j|^α) ≤ κ*(N : ℝ)*L^(-g) from hw.le) hn₀.le).trans hThreshold
  have hHalfLog : L/2 ≤ l := by
    have h := Real.log_le_log (show 0 < (N : ℝ)/2 by positivity) hHalf
    rw [Real.log_div hN₀.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
    linarith [show 2*Real.log 2 ≤ L from hLogN]
  have hExp : Real.exp (-l^2/2) ≤ Real.exp (-L^2/D) := by
    apply Real.exp_le_exp.mpr
    have h₀ : L^2/8 ≤ l^2/2 := by
      nlinarith [pow_le_pow_left₀ (show 0 ≤ L/2 by positivity) hHalfLog (2 : ℕ)]
    have h₁ : L^2/D ≤ L^2/8 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (le_max_right _ _)
    simpa only [neg_div] using neg_le_neg (h₁.trans h₀)
  have hg : loss = g := by dsimp only [loss,g,p,q]; ring
  rw [hg]
  exact ((measureReal_mono hSub).trans hG).trans
    (mul_le_mul (le_max_left _ _) hExp (Real.exp_nonneg _) hD.le)

/-- Fixed-minor lower-tail bound for the full quadratic form in `stestimate`. -/
theorem eventually_correlated_smallAlpha_quadratic_tail {α ϖ ε a B K : ℝ}
    (hα : α ∈ Ioo 0 2) (ha : a ∈ Ioc 2 4) (hϖ : ϖ < 1/2)
    (hε : 0 < ε) (hB : 0 < B) (hK : 0 < K) (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, 0 < η → (N : ℝ)^(-ϖ) ≤ η →
      ∀ n ≤ N, (N : ℝ)/2 ≤ (n : ℝ) →
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.PosSemidef → ε*(N : ℝ) ≤ A.trace →
      A.trace ≤ K*(N : ℝ) → (∑ j, ∑ k, (A j k)^2) ≤ (N : ℝ)/η^2 →
      (∑ j, (A j j)^(a/2))/(n : ℝ) ≤ B →
      let g := 8*((a-α)/(a-2))/((a-α)/(2-α))
      let L := Real.log N
      let s := 2*Real.log 2*L^(-2*((g+2)/α))
      let removed := Measure.pi (fun _ : Fin n => (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν))))
      removed.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤ C*Real.exp (-L^2/C) := by
  let g := 8*((a-α)/(a-2))/((a-α)/(2-α))
  obtain ⟨κ,D,hκ,hD,hGauss⟩ := eventually_correlatedGaussian_smallAlpha_lower hα ha hϖ hε hB
  obtain ⟨C,hC,hTail⟩ := eventually_smallAlpha_quadratic_tail_of_gaussian hα hκ hK hD (g := g) p law
  refine ⟨C,hC,?_⟩
  filter_upwards [hGauss,hTail] with N hGauss hTail
  intro η hη hHeight n hn hHalf A hA hTrace hTraceUp hWard hMoments loss L s removed
  exact (hTail n hn hA hTraceUp (hGauss η hη hHeight n hn hHalf hA hTrace hWard hMoments)).1

end LevyProbe
