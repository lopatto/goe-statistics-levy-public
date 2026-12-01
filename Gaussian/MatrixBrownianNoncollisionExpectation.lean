module

public import Gaussian.MatrixBrownianNoncollisionLocalization

/-! Expectation bounds for the clipped logarithmic stop. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace LevyProbe

/-- The expectation of the bounded stopped log controls the sampled small-Vandermonde event. -/
theorem mul_measureReal_vandermonde_lt_le_clippedLogDeficit {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → UpperEntries n}
    (hX : AEMeasurable X P) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ((2 : ℝ)⁻¹ * (Real.log b - Real.log a)) *
        P.real {ω | ascendingGOEVandermondeSq (X ω) < a} ≤
      (2 : ℝ)⁻¹ * Real.log b -
        ∫ ω, clippedDysonLogVandermonde (a/2) b (ascendingGOEEigenvalue (X ω)) ∂P := by
  let F (ω : Ω) := clippedDysonLogVandermonde (a/2) b (ascendingGOEEigenvalue (X ω))
  let L := (2 : ℝ)⁻¹ * Real.log (a/2)
  let U := (2 : ℝ)⁻¹ * Real.log b
  let c := (2 : ℝ)⁻¹ * (Real.log b - Real.log a)
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.log_le_log ha hab))
  have hFBound (ω : Ω) : L ≤ F ω ∧ F ω ≤ U :=
    clippedDysonLogVandermonde_bounds (half_pos ha) ((by linarith : a/2 ≤ a).trans hab) _
  have hF : Integrable F P := by
    refine Integrable.of_bound (((continuous_clippedDysonLogVandermonde (half_pos ha)).comp
      (continuous_ascendingGOEEigenvalues n)).measurable.comp_aemeasurable hX).aestronglyMeasurable
      (|L| + |U|) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h := hFBound ω
    exact ⟨le_trans (by linarith [neg_abs_le L, abs_nonneg U]) h.1,
      h.2.trans (by linarith [le_abs_self U, abs_nonneg L])⟩
  let G (ω : Ω) := U - F ω
  have hGi : Integrable G P := (integrable_const U).sub hF
  have hGn : 0 ≤ᵐ[P] G := ae_of_all _ fun ω => sub_nonneg.mpr (hFBound ω).2
  have hSub : {ω | ascendingGOEVandermondeSq (X ω) < a} ⊆ {ω | c ≤ G ω} := by
    intro ω hω
    have hClip : max (a/2) (min b (ascendingGOEVandermondeSq (X ω))) ≤ a :=
      max_le (by linarith) ((min_le_right _ _).trans hω.le)
    have hPos : 0 < max (a/2) (min b (ascendingGOEVandermondeSq (X ω))) :=
      (half_pos ha).trans_le (le_max_left _ _)
    have hUpper : F ω ≤ (2 : ℝ)⁻¹ * Real.log a :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hPos hClip) (by norm_num)
    change c ≤ G ω
    dsimp only [c, G, U]
    linarith
  change c * P.real {ω | ascendingGOEVandermondeSq (X ω) < a} ≤ U - ∫ ω, F ω ∂P
  calc
    _ ≤ c * P.real {ω | c ≤ G ω} := mul_le_mul_of_nonneg_left (measureReal_mono hSub) hc
    _ ≤ ∫ ω, G ω ∂P := mul_meas_ge_le_integral_of_nonneg hGn hGi c
    _ = _ := by unfold G; rw [integral_sub (integrable_const U) hF]; simp

private theorem setIntegral_abs_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P)
    {A : Set Ω} (hA : MeasurableSet A) :
    (∫ ω in A, |f ω| ∂P) ≤ Real.sqrt (∫ ω, (f ω)^2 ∂P) * Real.sqrt (P.real A) := by
  let I (ω : Ω) : ℝ := A.indicator (fun _ => 1) ω
  have hI : MemLp I 2 P := (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  have hF : MemLp (fun ω => |f ω|) 2 P := by simpa only [Real.norm_eq_abs] using hf.norm
  have hI₀ : 0 ≤ᵐ[P] I := ae_of_all _ fun ω => by
    by_cases hx : ω ∈ A <;> simp [I, hx]
  have h : (∫ ω, |f ω| * I ω ∂P) ≤
      (∫ ω, |f ω| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
        (∫ ω, I ω ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
    have hpq : (2 : ℝ).HolderConjugate 2 := by
      rw [Real.holderConjugate_iff]
      norm_num
    apply integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun _ => abs_nonneg _) hI₀
    · simpa using hF
    · simpa using hI
  have hL : (fun ω => |f ω| * I ω) = A.indicator (fun ω => |f ω|) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp [I, hω]
    · simp [I, hω]
  have hR : (fun ω => I ω ^ (2 : ℝ)) = I := by
    funext ω
    by_cases hω : ω ∈ A
    · simp [I, hω]
    · simp [I, hω]
  rw [hL, integral_indicator hA, hR] at h
  rw [show (∫ ω, I ω ∂P) = P.real A from by
    unfold I
    rw [integral_indicator_const _ hA]
    simp] at h
  have hSq (ω : Ω) : |f ω|^(2 : ℝ) = (f ω)^2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simpa only [one_div, Real.sqrt_eq_rpow, hSq] using h

/-- A bounded stopped increment with a small local residual has small mean. The complement
is controlled by the bounded observable and the L² norm of the complete prediction. -/
theorem abs_integral_stopped_grid_le_of_small_remainder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z Y S : Ω → ℝ}
    (hZ : Integrable Z P) (hY : MemLp Y 2 P) (hS : Integrable S P)
    (hMean : (∫ ω, Y ω ∂P) = 0)
    {A : Set Ω} (hA : MeasurableSet A) {M ε : ℝ}
    (hBound : ∀ ω, |Z ω| ≤ M)
    (hLocal : ∀ ω ∈ A, |Z ω - Y ω| ≤ ε * S ω)
    (hSnn : ∀ ω, 0 ≤ S ω) (hε : 0 ≤ ε) :
    |∫ ω, Z ω ∂P| ≤ ε * (∫ ω, S ω ∂P) + M * P.real Aᶜ +
      Real.sqrt (∫ ω, (Y ω)^2 ∂P) * Real.sqrt (P.real Aᶜ) := by
  let D (ω : Ω) := |Z ω - Y ω|
  have hYi := hY.integrable (by norm_num)
  have hD : Integrable D P := (hZ.sub hYi).abs
  have hExpect : (∫ ω, Z ω ∂P) = ∫ ω, Z ω - Y ω ∂P := by
    rw [integral_sub hZ hYi, hMean, sub_zero]
  rw [hExpect]
  change ‖∫ ω, Z ω - Y ω ∂P‖ ≤ _
  calc
    _ ≤ ∫ ω, D ω ∂P := norm_integral_le_integral_norm _
    _ = (∫ ω in A, D ω ∂P) + ∫ ω in Aᶜ, D ω ∂P :=
      (integral_add_compl hA hD).symm
    _ ≤ ε * (∫ ω, S ω ∂P) + M * P.real Aᶜ +
        Real.sqrt (∫ ω, (Y ω)^2 ∂P) * Real.sqrt (P.real Aᶜ) := by
      have hGood : (∫ ω in A, D ω ∂P) ≤ ε * ∫ ω, S ω ∂P := by
        calc
          _ ≤ ∫ ω in A, ε * S ω ∂P := by
            exact integral_mono_ae hD.integrableOn (hS.const_mul _).integrableOn
              (ae_restrict_mem hA |>.mono hLocal)
          _ ≤ ∫ ω, ε * S ω ∂P :=
            integral_mono_measure Measure.restrict_le_self
              (ae_of_all _ fun ω => mul_nonneg hε (hSnn ω)) (hS.const_mul _)
          _ = _ := integral_const_mul _ _
      have hBad : (∫ ω in Aᶜ, D ω ∂P) ≤ M * P.real Aᶜ +
          Real.sqrt (∫ ω, (Y ω)^2 ∂P) * Real.sqrt (P.real Aᶜ) := by
        calc
          _ ≤ ∫ ω in Aᶜ, M + |Y ω| ∂P := by
            apply integral_mono hD.integrableOn ((integrable_const M).add hYi.abs).integrableOn
            intro ω
            exact ((abs_sub_le (Z ω) 0 (Y ω)).trans_eq (by
              rw [sub_zero, zero_sub, abs_neg])).trans (add_le_add (hBound ω) le_rfl)
          _ = M * P.real Aᶜ + ∫ ω in Aᶜ, |Y ω| ∂P := by
            rw [integral_add (integrable_const M) hYi.abs.integrableOn, setIntegral_const]
            simp [mul_comm]
          _ ≤ _ := add_le_add le_rfl (setIntegral_abs_le_sqrt_mul_sqrt hY hA.compl)
      exact (add_le_add hGood hBad).trans_eq (by ring)

end LevyProbe
