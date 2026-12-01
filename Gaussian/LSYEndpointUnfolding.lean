module

public import Gaussian.FactorialTestAffine
public import Gaussian.DysonOUForward

/-! Exact unfolding identities at the two endpoints of the LSY comparison. -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace LevyProbe

/-- `correlation`: the unfolded factorial expectation depends only on
the law of the ascending eigenvalue vector. -/
theorem factorialTest_eq_integral_ascendingLaw {n k : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] (E ρ : ℝ) {F : (Fin k → ℝ) → ℝ} (hF : Measurable F)
    {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) :
    factorialTest μ E ρ F = ∫ x : Fin n → ℝ,
      ∑ ι : Fin k ↪ Fin n, F (fun i => (n : ℝ)*ρ*(x (ι i)-E)) ∂(μ.map ascendingGOEEigenvalue) := by
  have hAsc : Measurable (ascendingGOEEigenvalue : UpperEntries n → Fin n → ℝ) :=
    (continuous_ascendingGOEEigenvalues n).measurable
  have hTest : Measurable (fun x : Fin n → ℝ =>
      ∑ ι : Fin k ↪ Fin n, F (fun i => (n : ℝ)*ρ*(x (ι i)-E))) := by
    apply Finset.measurable_sum
    intro ι hι
    exact hF.comp (Measurable.of_eval fun i => by fun_prop)
  choose σ hσ using (fun x : UpperEntries n => exists_perm_ascendingGOEEigenvalue x)
  have h := factorialTest_map_eq_integral_relabelled μ (X := id) measurable_id.aemeasurable σ E ρ hF hB
  rw [Measure.map_id] at h
  rw [h,integral_map hAsc.aemeasurable hTest.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun x => Finset.sum_congr rfl fun ι _ => congrArg F (funext fun i => ?_)
  rw [hσ x]
  rfl

/-- `universalityperturbation2`: the finite additive GOE endpoint is unfolded
exactly by dilating its density and inversely dilating its target energy.
This accounts for the factor `sqrt (1+h)` in LSY (3.6). -/
theorem factorialTest_additive_goe_eq_scaled {n k : ℕ} {h : ℝ} (hh : 0 ≤ h) (E ρ : ℝ)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) :
    factorialTest (gaussianMixture (goe n) h) E ρ F =
      factorialTest (goe n) (E/dysonOUScale h) (ρ*dysonOUScale h) F := by
  let a := dysonOUScale h
  have ha : 0 < a := dysonOUScale_pos hh
  have hScale : Measurable (fun x : Fin n → ℝ => a • x) := by fun_prop
  have hTest : Measurable (fun x : Fin n → ℝ =>
      ∑ ι : Fin k ↪ Fin n, F (fun i => (n : ℝ)*ρ*(x (ι i)-E))) := by
    apply Finset.measurable_sum
    intro ι hι
    exact hF.comp (Measurable.of_eval fun i => by fun_prop)
  rw [factorialTest_eq_integral_ascendingLaw _ _ _ hF hB,gaussianMixture_goe_ascending_eq_scaled n hh,
    integral_map hScale.aemeasurable hTest.aestronglyMeasurable,
    factorialTest_eq_integral_ascendingLaw _ _ _ hF hB]
  apply integral_congr_ae
  refine ae_of_all _ fun x => Finset.sum_congr rfl fun ι _ => congrArg F (funext fun i => ?_)
  change (n : ℝ)*ρ*(a*x (ι i)-E) = (n : ℝ)*(ρ*a)*(x (ι i)-E/a)
  field_simp [ha.ne']

/-- Unfolding at a new energy and density amounts to an affine change of
the test's microscopic arguments in the original finite expectation. -/
theorem factorialTest_eq_affine_unfolded_test {n k : ℕ} (μ : Measure (UpperEntries n))
    [IsFiniteMeasure μ] (E E₀ ρ : ℝ) {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) :
    factorialTest μ E ρ F =
      factorialTest μ E₀ ρ₀ (fun v => F (fun i => (ρ/ρ₀)*v i+(n : ℝ)*ρ*(E₀-E))) := by
  let G : (Fin k → ℝ) → ℝ := fun v => F (fun i => (ρ/ρ₀)*v i+(n : ℝ)*ρ*(E₀-E))
  have hG : Measurable G := hF.comp (Measurable.of_eval fun i => by fun_prop)
  rw [factorialTest_eq_integral_factorialSum μ E ρ hF hB,
    factorialTest_eq_integral_factorialSum μ E₀ ρ₀ hG (fun v => hB _)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => Finset.sum_congr rfl fun ι _ => congrArg F (funext fun i => ?_)
  change (n : ℝ)*ρ*(eigenvalue x (ι i)-E) = (ρ/ρ₀)*((n : ℝ)*ρ₀*(eigenvalue x (ι i)-E₀))+
    (n : ℝ)*ρ*(E₀-E)
  field_simp [hρ₀]
  ring

/-- `universalityperturbation2`: the final microscopic shift of the
raw target energy from the chosen final classical location remains in
the test, together with the precise final-to-earlier density ratio. -/
theorem factorialTest_lsy_affine_centered_endpoint {n k : ℕ} (u : UpperEntries n)
    {a : ℝ} (ha : 0 < a) (s b γ E ρ : ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {F : (Fin k → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ v, ‖F v‖ ≤ B) :
    factorialTest (gaussianFrom u s) E ρ F =
      factorialTest (gaussianFrom (a • centeredDiagonalEntries b u) (a^2*s)) (a*(γ-b)) ρ₀
        (fun v => F (fun i => (ρ/(a*ρ₀))*v i+(n : ℝ)*ρ*(γ-E))) := by
  let G : (Fin k → ℝ) → ℝ := fun v => F (fun i => (ρ/(a*ρ₀))*v i+(n : ℝ)*ρ*(γ-E))
  have hG : Measurable G := hF.comp (Measurable.of_eval fun i => by fun_prop)
  calc
    _ = factorialTest (gaussianFrom u s) γ (a*ρ₀) G :=
      factorialTest_eq_affine_unfolded_test _ _ _ _ (mul_pos ha hρ₀).ne' hF hB
    _ = _ := by
      simpa only [mul_div_cancel_left₀ ρ₀ ha.ne'] using
        (factorialTest_gaussianFrom_centeredDiagonal_scale u ha s b γ (a*ρ₀) hG (fun v => hB _)).symm

end LevyProbe
