module

public import EntryLaw.DenominatorScales
public import EntryLaw.RemovalLowerTail

/-! The deterministic Laplace parameters used in the finite-minor lower-tail bounds. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Topology

namespace LevyProbe

/-- The exact negative exponent at the selected Laplace parameter. -/
theorem denominatorThreshold_laplace_exponent_eq {α η κ loss : ℝ}
    (hα : α ∈ Ioo 1 2) {N u : ℕ} (hN : 0 < N)
    (hLog : 0 < Real.log N) (hη : 0 < η) (hu : u < denominatorInductionDepth N) :
    let s := denominatorThreshold α N η u
    let t := Real.sqrt (2*Real.log 2/s)
    let G₀ := κ*(N : ℝ)*(denominatorThreshold α N η (u+1))^(1-α/2)/(Real.log N)^loss
    (|t|^α/(N : ℝ))*G₀ =
      κ*(2*Real.log 2)^(α/2)*(Real.log N)^(10*α-loss) := by
  let s := denominatorThreshold α N η u
  let L := Real.log N
  let t := Real.sqrt (2*Real.log 2/s)
  let B := (denominatorThreshold α N η (u+1))^(1-α/2)
  have hs : 0 < s := (denominatorThreshold_bounds hα hLog hη u).1
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlogTwo : 0 < 2*Real.log 2 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
  change |t|^α/(N : ℝ) * (κ*(N : ℝ)*B/L^loss) = κ*(2*Real.log 2)^(α/2)*L^(10*α-loss)
  have ht : |t|^α = (2*Real.log 2)^(α/2)/s^(α/2) := by
    dsimp only [t]
    have hh : 0 ≤ 2*Real.log 2/s := div_nonneg hlogTwo.le hs.le
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hh,
      show (1/2:ℝ)*α=α/2 by ring, Real.div_rpow hlogTwo.le hs.le]
  have hNext : B/(s^(α/2)*L^loss) = L^(10*α-loss) :=
    denominatorThreshold_gaussianExponent hα hLog hη hu
  rw [ht, ← hNext]
  field_simp [hn.ne', (Real.rpow_pos_of_pos hs (α/2)).ne',
    (Real.rpow_pos_of_pos hLog loss).ne']

/-- The positive exponent in the retained law, including the chosen Laplace parameter. -/
theorem denominatorThreshold_laplace_trace_le {α ϖ η K trace : ℝ} (hα : α ∈ Ioo 1 2)
    (p : Cutoffs α) {N u : ℕ} (hN : 0 < N) (hLog : 0 < Real.log N) (hη : 0 < η)
    (hHeight : (N : ℝ)^(-ϖ) ≤ η)
    (hRange : η ≤ (Real.log N)^(-20/(1-(2/α-1))))
    (hu : u < denominatorInductionDepth N) (hK : 0 ≤ K) (hTrace : trace ≤ K*N) :
    let s := denominatorThreshold α N η u
    let t := Real.sqrt (2*Real.log 2/s)
    t^2 * (N : ℝ)^(-1-p.ν*(2-α)) * (Real.log N)^2 * trace ≤
      (2*Real.log 2*K) * (N : ℝ)^(-(2-α)*(p.ν-ϖ/α)) * (Real.log N)^22 := by
  let s := denominatorThreshold α N η u
  have hs : 0 < s := (denominatorThreshold_bounds hα hLog hη u).1
  have hlogTwo : 0 ≤ 2*Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)
  have hBound := denominatorThreshold_trace_error_le hα p hN hLog hη hHeight hRange hu hK hTrace
  change (Real.sqrt (2*Real.log 2/s))^2 * (N : ℝ)^(-1-p.ν*(2-α)) * (Real.log N)^2 * trace ≤ _
  rw [Real.sq_sqrt (div_nonneg hlogTwo hs.le)]
  calc
    _ = (2*Real.log 2) * (s⁻¹ * (N : ℝ)^(-1-p.ν*(2-α)) * (Real.log N)^2 * trace) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hBound hlogTwo).trans_eq (by ring)

/-- For large sizes the Gaussian-coordinate union exception remains of
quadratic-logarithmic order after multiplication by the dimension. -/
theorem gaussian_union_remainder_le {N : ℕ} (hN : 0 < N) (hLog : 4 ≤ Real.log N) :
    2*(N : ℝ)*Real.exp (-(Real.log N)^2/2) ≤ 2*Real.exp (-(Real.log N)^2/4) := by
  let L := Real.log N
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hL : 0 ≤ L := by linarith [show 4 ≤ L from hLog]
  have hL₂ := mul_le_mul_of_nonneg_right hLog hL
  have hEq : (N : ℝ) * Real.exp (-L^2/2) = Real.exp (L-L^2/2) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hn, neg_div]
  change 2*(N : ℝ)*Real.exp (-L^2/2) ≤ _
  rw [mul_assoc, hEq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)


/-- At the inductive denominator, a Gaussian lower tail with at most eight
logarithmic powers of loss gives the needed exponential bound for both rows. -/
theorem eventually_removed_and_stable_denominator_lt_le {α ϖ κ K D loss : ℝ}
    (hα : α ∈ Ioo 1 2) (p : Cutoffs α) (law : EntryLaw α)
    (hϖ : 0 ≤ ϖ) (hϖν : ϖ < p.ν) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hD : 0 < D) (hLoss : loss ≤ 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (η : ℝ), 0 < η → (N : ℝ)^(-ϖ) ≤ η →
      η ≤ (Real.log N)^(-20/(1-(2/α-1))) →
      ∀ u < denominatorInductionDepth N, ∀ n ≤ N,
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.PosSemidef → A.trace ≤ K*N →
      let g₀ := κ*(N : ℝ)*(denominatorThreshold α N η (u+1))^(1-α/2)/(Real.log N)^loss
      (multivariateGaussian 0 A).real {w : EuclideanSpace ℝ (Fin n) | (∑ j, |w j|^α) < g₀}
        ≤ D * Real.exp (-(Real.log N)^2/D) →
      let s := denominatorThreshold α N η u
      let removed := Measure.pi (fun _ : Fin n => (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν))))
      let stable := Measure.pi (fun _ : Fin n => law.joint.map (stableEntryValue α N))
      removed.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤ C * Real.exp (-(Real.log N)^2/C) ∧
      stable.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤ C * Real.exp (-(Real.log N)^2/C) := by
  have hα' : α ∈ Ioo 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  obtain ⟨c, Er, hc, hEr, hRemoved⟩ := measureReal_removed_quadratic_small_le hα' p law
  let cₛ := (stableScale α)^α
  let b := (2*Real.log 2)^(α/2)
  let β := min c cₛ * κ * b
  let F := 2*(Real.exp 1*(1+D)+2)
  let C := max F (max D (max 4 β⁻¹))
  have hlogTwo : 0 < 2*Real.log 2 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hβ : 0 < β := mul_pos (mul_pos (lt_min hc (Real.rpow_pos_of_pos (stableScale_pos hα') _)) hκ)
    (Real.rpow_pos_of_pos hlogTwo _)
  have hC4 : 4 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC : 0 < C := zero_lt_four.trans_le hC4
  have hCβ : β⁻¹ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCD : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCF : F ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  have hLim := (tendsto_denominatorTraceExponent_zero hα p hϖ hϖν).const_mul
    (Er*(2*Real.log 2*K))
  rw [mul_zero] at hLim
  filter_upwards [hLim.eventually_lt_const zero_lt_one,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4,
    eventually_ge_atTop (1 : ℕ)] with N hSmall hL4 hN
  intro η hη hHeight hRange u hu n hn A hA hTrace g₀ hG₀ s removed stable
  let L := Real.log N
  let t := Real.sqrt (2*Real.log 2/s)
  let e := Real.exp (-L^2/C)
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) A
  have hnpos : 0 < N := Nat.succ_le_iff.mp hN
  have hLog₄ : 4 ≤ L := hL4
  have hL : 0 < L := zero_lt_four.trans_le hLog₄
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hs : 0 < s := (denominatorThreshold_bounds hα hL hη u).1
  have hVariance := denominatorThreshold_laplace_trace_le hα p hnpos hL hη hHeight hRange hu hK hTrace
  have hCorrection :
      Real.exp (Er*t^2*(N : ℝ)^(-1-p.ν*(2-α))*L^2*A.trace) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    calc
      _ = Er * (t^2 * (N : ℝ)^(-1-p.ν*(2-α)) * L^2 * A.trace) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hVariance hEr.le).trans
        (by simpa only [mul_assoc] using hSmall.le)
  have hDelay (R : ℝ) (hR : 0 < R) (hRC : R ≤ C) : Real.exp (-L^2/R) ≤ e := by
    apply Real.exp_le_exp.mpr
    simp only [neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg L) hR hRC
  have hGaussian : γ.real {w | (∑ j, |w j|^α) < g₀} ≤ D*e :=
    hG₀.trans (mul_le_mul_of_nonneg_left (hDelay D hD hCD) hD.le)
  have hUnion : 2*(N : ℝ)*Real.exp (-L^2/2) ≤ 2*e :=
    (gaussian_union_remainder_le hnpos hL4).trans
      (mul_le_mul_of_nonneg_left (hDelay 4 zero_lt_four hC4) (by norm_num))
  have hBase := denominatorThreshold_laplace_exponent_eq (κ := κ) (loss := loss)
    hα hnpos hL hη hu
  have hWide : L^2 ≤ L^(10*α-loss) :=
    log_sq_le_gaussianExponent hα hLoss ((by norm_num : (1 : ℝ) ≤ 4).trans hL4)
  have hCoeff : 1/C ≤ β := by
    have hh := one_div_le_one_div_of_le (inv_pos.mpr hβ) hCβ
    simpa only [one_div, inv_inv] using hh
  have hExp (a : ℝ) (ha : min c cₛ ≤ a) : Real.exp (-(a*|t|^α/(N : ℝ))*g₀) ≤ e := by
    apply Real.exp_le_exp.mpr
    have h1 : β ≤ a*κ*b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hκ.le)
        (Real.rpow_nonneg hlogTwo.le _)
    have h2 : (1/C)*L^2 ≤ (a*κ*b)*L^(10*α-loss) :=
      mul_le_mul (hCoeff.trans h1) hWide (sq_nonneg _) (hβ.le.trans h1)
    have hA : -(a*|t|^α/(N : ℝ))*g₀ = -((a*κ*b)*L^(10*α-loss)) := by
      calc
        _ = -a * ((|t|^α/(N : ℝ))*g₀) := by ring
        _ = _ := by rw [hBase]; dsimp only [b]; ring
    rw [hA]
    exact (neg_le_neg h2).trans_eq (by ring)
  have hRemoved' := hRemoved N n hnpos hn hA s hs g₀
  have hStable' := measureReal_scaledStable_quadratic_small_le hα' law hnpos hA hs g₀
  change removed.real {x | x ⬝ᵥ A *ᵥ x < s} ≤ C*e ∧ stable.real {x | x ⬝ᵥ A *ᵥ x < s} ≤ C*e
  constructor
  · calc
      _ ≤ _ := hRemoved'
      _ ≤ 2*((e+D*e)*Real.exp 1+2*e) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add _ hUnion
        exact mul_le_mul (add_le_add (hExp c (min_le_left _ _)) hGaussian) hCorrection
          (by positivity) (by positivity)
      _ = F*e := by dsimp only [F]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCF he
  · calc
      _ ≤ _ := hStable'
      _ ≤ 2*(e+D*e) := mul_le_mul_of_nonneg_left
        (add_le_add (hExp cₛ (min_le_right _ _)) hGaussian) (by norm_num)
      _ ≤ 2*((e+D*e)*Real.exp 1+2*e) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hE : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp (by norm_num)
        exact (le_mul_of_one_le_right (by positivity) hE).trans (le_add_of_nonneg_right (by positivity))
      _ = F*e := by dsimp only [F]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCF he

end LevyProbe
