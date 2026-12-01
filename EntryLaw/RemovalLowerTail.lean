module

public import EntryLaw.RemovalLaplace
public import EntryLaw.StableEntryTails

/-! Markov and favorable Gaussian event bounds for independent removal rows. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace LevyProbe

/-- Split a Laplace expectation according to a lower bound on its exponent. -/
theorem integral_exp_neg_mul_le_add_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    (∫ x, Real.exp (-a * f x) ∂μ) ≤ Real.exp (-a*s) + μ.real {x | f x < s} := by
  let g (x : Ω) := Real.exp (-a * f x)
  let G : Set Ω := {x | s ≤ f x}
  have hG : MeasurableSet G := measurableSet_le measurable_const hf
  have hGN (x : Ω) : g x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hf₀ x))
  have hI : Integrable g μ := by
    refine (integrable_const 1).mono' (by unfold g; fun_prop) (ae_of_all _ fun x => ?_)
    have hp : 0 < g x := Real.exp_pos _
    simpa only [Real.norm_eq_abs, abs_of_pos hp] using hGN x
  change (∫ x, g x ∂μ) ≤ _
  rw [← integral_add_compl hG hI]
  have hb : Gᶜ = {x | f x < s} := by ext x; simp [G, not_le]
  have hMain : (∫ x in G, g x ∂μ) ≤ Real.exp (-a*s) := by
    calc
      _ ≤ ∫ _x : Ω in G, Real.exp (-a*s) ∂μ := by
        refine setIntegral_mono_on hI.integrableOn (integrable_const _) hG fun x hx => ?_
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (show s ≤ f x from hx) (neg_nonpos.mpr ha))
      _ = μ.real G * Real.exp (-a*s) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one
  have hBad : (∫ x in Gᶜ, g x ∂μ) ≤ μ.real {x | f x < s} := by
    calc
      _ ≤ ∫ _x : Ω in Gᶜ, (1 : ℝ) ∂μ :=
        setIntegral_mono_on hI.integrableOn (integrable_const _) hG.compl fun x _ => hGN x
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one, hb]
  exact add_le_add hMain hBad

/-- The choice of Laplace parameter in the manuscript gives a factor two in
the strict lower-tail bound. -/
theorem measureReal_lt_le_two_integral_quadratic_laplace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) {s : ℝ} (hs : 0 < s) :
    let t := Real.sqrt (2*Real.log 2/s)
    μ.real {x | f x < s} ≤ 2 * ∫ x, Real.exp (-(t^2 * f x) / 2) ∂μ := by
  let t := Real.sqrt (2*Real.log 2/s)
  let g (x : Ω) := Real.exp (-(t^2 * f x) / 2)
  have hT : t^2 = 2*Real.log 2/s := Real.sq_sqrt
    (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)) hs.le)
  have hI : Integrable g μ := by
    refine (integrable_const 1).mono' (by unfold g; fun_prop) (ae_of_all _ fun x => ?_)
    have hp : 0 < g x := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_pos hp]
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (hf₀ x))) (by norm_num)
  have hSub : {x | f x < s} ⊆ {x | (1/2 : ℝ) ≤ g x} := by
    intro x hx
    have hn : -(t^2*s)/2 ≤ -(t^2*f x)/2 := by
      have hh := mul_le_mul_of_nonneg_left (show f x ≤ s from hx.le) (sq_nonneg t)
      linarith
    have heq : -(t^2*s)/2 = -Real.log 2 := by rw [hT]; field_simp [hs.ne']
    have he : Real.exp (-Real.log 2) = 1/2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    exact he.symm.trans_le (Real.exp_le_exp.mpr (heq.symm ▸ hn))
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hI (1/2)
  have hP : μ.real {x | f x < s} ≤ μ.real {x | (1/2 : ℝ) ≤ g x} := measureReal_mono hSub
  linarith only [hm, hP]

/-- Fixed-minor lower-tail bound from the retained-row Laplace comparison.
The exceptional Gaussian event is measured using the exact covariance law. -/
theorem measureReal_removed_quadratic_small_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N n : ℕ), 0 < N → n ≤ N →
      ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.PosSemidef → ∀ s : ℝ, 0 < s → ∀ g₀ : ℝ,
      let t := Real.sqrt (2*Real.log 2/s)
      let μ := Measure.pi (fun _ : Fin n => (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν))))
      let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) A
      let G (w : EuclideanSpace ℝ (Fin n)) := ∑ j, |w j|^α
      μ.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤
        2 * ((Real.exp (-(c * |t|^α / (N : ℝ))*g₀) + γ.real {w | G w < g₀}) *
          Real.exp (C*t^2*(N : ℝ)^(-1-p.ν*(2-α))*(Real.log N)^2*A.trace) +
          2*(N : ℝ)*Real.exp (-(Real.log N)^2/2)) := by
  obtain ⟨c, C, hc, hC, hL⟩ := integral_removed_quadratic_exp_le hα p law
  refine ⟨c, C, hc, hC, ?_⟩
  intro N n hN hn A hA s hs g₀
  let t := Real.sqrt (2*Real.log 2/s)
  let ν := (scaledEntryLaw law N).map (middlePart ((N : ℝ)^(-p.ν)))
  let μ := Measure.pi (fun _ : Fin n => ν)
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) A
  let G (w : EuclideanSpace ℝ (Fin n)) := ∑ j, |w j|^α
  let a := c*|t|^α/(N : ℝ)
  let D := Real.exp (C*t^2*(N : ℝ)^(-1-p.ν*(2-α))*(Real.log N)^2*A.trace)
  let Q (x : Fin n → ℝ) := x ⬝ᵥ (A *ᵥ x)
  have hmid : Measurable (middlePart ((N : ℝ)^(-p.ν))) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmid.aemeasurable).2 inferInstance
  have hQM : Measurable Q := by unfold Q dotProduct Matrix.mulVec; fun_prop
  have hQ₀ (x : Fin n → ℝ) : 0 ≤ Q x := by simpa only [Q, star_trivial] using hA.dotProduct_mulVec_nonneg x
  have hGM : Measurable G := by unfold G; fun_prop
  have hG₀ (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ G w :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have ha : 0 ≤ a := by unfold a; positivity
  have hTransport :
      (∫ w, Real.exp (-a * G w) ∂γ) =
      ∫ y, Real.exp (-a * G (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) y))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    have hΦ : Measurable (fun w => Real.exp (-a * G w)) := by fun_prop
    dsimp only [γ]
    rw [multivariateGaussian, integral_map (by fun_prop) hΦ.aestronglyMeasurable]
    simp only [zero_add]
  have hLaplace : (∫ x, Real.exp (-(t^2 * Q x)/2) ∂μ) ≤
      (∫ w, Real.exp (-a*G w) ∂γ) * D + 2*(N : ℝ)*Real.exp (-(Real.log N)^2/2) := by
    have haNeg : -a = -c*|t|^α/(N : ℝ) := by dsimp only [a]; ring
    rw [hTransport]
    simp_rw [haNeg]
    exact hL N n hN hn hA t
  change μ.real {x | Q x < s} ≤ _
  refine (measureReal_lt_le_two_integral_quadratic_laplace μ hQM hQ₀ hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine hLaplace.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (le_refl _))
  exact integral_exp_neg_mul_le_add_measureReal γ hGM hG₀ ha g₀


/-- Exact characteristic function of the original stable summand at the matrix scale. -/
theorem charFun_scaledStableEntryValue {α : ℝ} (hα : α ∈ Ioo 0 2) (law : EntryLaw α)
    {N : ℕ} (hN : 0 < N) (u : ℝ) :
    charFun (law.joint.map (stableEntryValue α N)) u =
      (Real.exp (-(stableScale α)^α * |u|^α / (N : ℝ)) : ℂ) := by
  let s := (N : ℝ)^(-1/α)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs : 0 < s := Real.rpow_pos_of_pos hn _
  unfold stableEntryValue
  change charFun (law.joint.map (fun x : ℝ × ℝ => s*x.1)) u = _
  rw [charFun_map_mul_comp measurable_fst.aemeasurable]
  have hChar : charFun (law.joint.map Prod.fst) (s*u) =
      (Real.exp (-(Real.rpow (stableScale α) α) * Real.rpow |s*u| α) : ℂ) := by
    rw [charFun_apply_real]
    convert law.stable.2 (s*u) using 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => congrArg Complex.exp (by ring)
  have hPow : |s*u|^α = |u|^α / (N : ℝ) := by
    rw [abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg u)]
    dsimp only [s]
    rw [← Real.rpow_mul hn.le, show (-1/α)*α = -1 by field_simp [hα.1.ne'],
      Real.rpow_neg hn.le, Real.rpow_one]
    ring
  rw [hChar]
  simp only [Real.rpow_eq_pow, hPow]
  congr 2
  ring

/-- Gaussian linearization for the stable row has no positive comparison
error. It uses exactly the original positive semidefinite covariance. -/
theorem integral_scaledStable_quadraticExp_eq {α : ℝ} (hα : α ∈ Ioo 0 2) (law : EntryLaw α)
    {N n : ℕ} (hN : 0 < N) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (t : ℝ) :
    (∫ x : Fin n → ℝ, Real.exp (-(t^2 * (x ⬝ᵥ (A *ᵥ x)))/2)
      ∂Measure.pi (fun _ : Fin n => law.joint.map (stableEntryValue α N))) =
      ∫ w : EuclideanSpace ℝ (Fin n),
        Real.exp (-(stableScale α)^α * |t|^α / (N : ℝ) * ∑ j, |w j|^α)
        ∂multivariateGaussian 0 A := by
  let ν := law.joint.map (stableEntryValue α N)
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_stableEntryValue α N).aemeasurable).2 inferInstance
  have h := integral_quadratic_exp_eq_gaussian_charProduct ν hA t
  apply Complex.ofReal_injective
  rw [h, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    dsimp only [ν]
    simp_rw [charFun_scaledStableEntryValue hα law hN, ← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg (w j))]
    ring

/-- The pure stable fixed-minor lower bound, with only the Gaussian low sum
as an exception. -/
theorem measureReal_scaledStable_quadratic_small_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (law : EntryLaw α) {N n : ℕ} (hN : 0 < N) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {s : ℝ} (hs : 0 < s) (g₀ : ℝ) :
    let t := Real.sqrt (2*Real.log 2/s)
    let μ := Measure.pi (fun _ : Fin n => law.joint.map (stableEntryValue α N))
    let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) A
    μ.real {x | x ⬝ᵥ (A *ᵥ x) < s} ≤
      2 * (Real.exp (-((stableScale α)^α * |t|^α / (N : ℝ))*g₀) +
        γ.real {w | (∑ j, |w j|^α) < g₀}) := by
  let t := Real.sqrt (2*Real.log 2/s)
  let ν := law.joint.map (stableEntryValue α N)
  let μ := Measure.pi (fun _ : Fin n => ν)
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) A
  let G (w : EuclideanSpace ℝ (Fin n)) := ∑ j, |w j|^α
  let a := (stableScale α)^α * |t|^α/(N : ℝ)
  let Q (x : Fin n → ℝ) := x ⬝ᵥ (A *ᵥ x)
  let _ : IsProbabilityMeasure law.joint := law.probability
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_stableEntryValue α N).aemeasurable).2 inferInstance
  have hQM : Measurable Q := by unfold Q dotProduct Matrix.mulVec; fun_prop
  have hQ₀ (x : Fin n → ℝ) : 0 ≤ Q x := by simpa only [Q, star_trivial] using hA.dotProduct_mulVec_nonneg x
  have hGM : Measurable G := by unfold G; fun_prop
  have hG₀ (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ G w :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have ha : 0 ≤ a := by
    dsimp only [a]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (stableScale_pos hα).le _) (Real.rpow_nonneg (abs_nonneg _) _))
      (Nat.cast_nonneg N)
  have hL : (∫ x, Real.exp (-(t^2*Q x)/2) ∂μ) = ∫ w, Real.exp (-a*G w) ∂γ := by
    rw [integral_scaledStable_quadraticExp_eq hα law hN hA t]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by
      dsimp only [a, G]
      congr 1
      ring
  change μ.real {x | Q x < s} ≤ _
  refine (measureReal_lt_le_two_integral_quadratic_laplace μ hQM hQ₀ hs).trans ?_
  change 2 * (∫ x, Real.exp (-(t^2*Q x)/2) ∂μ) ≤ _
  rw [hL]
  exact mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le_add_measureReal γ hGM hG₀ ha g₀) (by norm_num)

end LevyProbe
