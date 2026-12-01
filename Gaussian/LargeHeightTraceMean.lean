module

public import Gaussian.LargeHeightSchurResponse
public import Gaussian.LargeHeightSchurMoment
import Gaussian.SchurFluctuationAveragingTraceMoment
import Gaussian.GOEStart
import Gaussian.GOEConditioning
import Local.BulkSpectralVariation

/-! The finite-size mean error of the normalized Gaussian trace at large height. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace LevyProbe

private theorem integral_norm_le_sqrt_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
  have hf₂ : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg₂ : MemLp (fun _ : Ω => (1 : ℂ)) (ENNReal.ofReal (2 : ℝ)) μ := memLp_const _
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf₂ hg₂
  simpa only [norm_one,mul_one,Real.rpow_two,integral_const,probReal_univ,one_smul,
    Real.one_rpow,one_pow,Real.sqrt_eq_rpow] using h

/-- For `universalityperturbation2`, the mean absolute deviation from the
physical trace is at the microscopic scale for all heights above a fixed
positive cutoff, uniformly in energy and in the deterministic diagonal. -/
theorem exists_integral_norm_traceResponse_le_largeHeight {H : ℝ} (hH : 0 < H) :
    ∃ K > 0, ∀ {n : ℕ}, 0 < n → ∀ (u : UpperEntries n),
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → ∀ {s E η : ℝ},
      0 ≤ s → s ≤ H^2/2 → H ≤ η → 1 ≤ (n : ℝ)*η →
      (∫ y, ‖traceResolvent y E η-freeStieltjes u s E η‖ ∂(gaussianFrom u s)) ≤
        K/((n : ℝ)*η) := by
  let A := H⁻¹
  let C := 3*(2*A/A+2*A*(A+2*A+3+A)/A^2+(2*A/A)^2)
  have hA : 0 < A := inv_pos.mpr hH
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨2*Real.sqrt C+60,by positivity,?_⟩
  intro n hn u hDiag s E η hs hsSmall hη hNη
  let μ := gaussianFrom u s
  let d := fun i => symmetricFill u i i
  let w := subordinatePoint u s E η
  let m := freeStieltjes u s E η
  let p := inversePole d w
  let e := fun (y : UpperEntries n) i => deformedDiagonalSchurError u y s i E η
  let Q := fun y => ∑ i, (p i)^2/(n : ℂ)*e y i
  let S := fun y => ∑ i, ‖e y i‖^2
  let _ : IsProbabilityMeasure μ := gaussianFrom_probability u s
  have hηpos : 0 < η := hH.trans_le hη
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDen : 0 < (n : ℝ)*η := mul_pos hN hηpos
  have hsη : s ≤ η^2/2 := hsSmall.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hH.le hη 2) (by norm_num))
  have hv := (freeStieltjes_isSubordination hn u (E := E) hs hηpos).1.le
  have hw : η ≤ w.im := by
    unfold w
    rw [subordinatePoint_im]
    exact le_add_of_nonneg_right (mul_nonneg hs hv)
  have hm : ‖m‖ ≤ A :=
    (freeStieltjes_norm_le_inv_height hn u hs hηpos).trans (inv_anti₀ hH hη)
  have hT : ∀ y : UpperEntries n, ‖traceResolvent y E η-m‖ ≤ 2*A := by
    intro y
    exact (norm_sub_le _ _).trans ((add_le_add
      ((norm_traceResolvent_le_inv_height hn y E η hηpos).trans (inv_anti₀ hH hη)) hm).trans_eq
      (by ring))
  have hCW : A*s ≤ w.im := by
    calc
      _ ≤ A*(H^2/2) := mul_le_mul_of_nonneg_left hsSmall hA.le
      _ = H/2 := by unfold A; field_simp [hH.ne']
      _ ≤ _ := (show H/2 ≤ H by linarith).trans (hη.trans hw)
  obtain ⟨_,hFix⟩ := stieltjesVector_diagonal_subordinatePoint hn u hDiag hs hηpos
  have hM : m.im ≤ A := (Complex.im_le_norm _).trans hm
  have hWT : (stieltjesVector d w).im ≤ A := by
    change (stieltjesVector (fun i => symmetricFill u i i) (subordinatePoint u s E η)).im ≤ _
    rw [hFix]
    exact hM
  have hQlp : MemLp Q 2 μ := memLp_finsetSum _ fun i _ =>
    (memLp_deformedDiagonalSchurError u hs i E η hηpos).const_mul _
  have hQ : (∫ y, ‖Q y‖^2 ∂μ) ≤ C*(((n : ℝ)*η)⁻¹)^2 := by
    exact integral_norm_sq_deformedDiagonalSchurErrorPoleAverage_le hn u hDiag hs E η
      hηpos hNη w m hw hA hCW hA.le (by positivity : 0 ≤ 2*A) hWT hM
      (bad := ∅) MeasurableSet.empty (by simpa using hηpos.le) (fun y _ => hT y)
  have hQ₁ : (∫ y, ‖Q y‖ ∂μ) ≤ Real.sqrt C/((n : ℝ)*η) := by
    refine (integral_norm_le_sqrt_integral_norm_sq hQlp).trans
      ((Real.sqrt_le_sqrt hQ).trans_eq ?_)
    rw [Real.sqrt_mul hC, Real.sqrt_sq (inv_nonneg.mpr hDen.le)]
    ring
  have hInt (i : Fin n) : Integrable (fun y => ‖e y i‖^2) μ :=
    (memLp_deformedDiagonalSchurError u hs i E η hηpos).integrable_norm_pow'
  have hSInt : Integrable S μ := integrable_finsetSum _ (fun i _ => hInt i)
  have hS : (∫ y, S y ∂μ) ≤ 15*s := by
    unfold S
    rw [integral_finsetSum _ fun i _ => hInt i]
    calc
      _ ≤ ∑ _i : Fin n, 15*s/(n : ℝ) := Finset.sum_le_sum fun i _ =>
        integral_norm_sq_deformedDiagonalSchurError_le_largeHeight u hDiag hs hηpos hsη i
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp [hN.ne']
  let k := 8/((n : ℝ)*η^3)
  have hK : 0 ≤ k := by unfold k; positivity
  have hdom (y : UpperEntries n) :
      ‖traceResolvent y E η-freeStieltjes u s E η‖ ≤ 2*‖Q y‖+k*S y := by
    have h := norm_traceResponse_le_largeHeight_schurError hn u y hDiag (E := E) hs hηpos hsη
    exact h.trans_eq (by unfold k S; ring)
  have h := integral_mono_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (((hQlp.integrable (by norm_num)).norm.const_mul 2).add (hSInt.const_mul k))
    (Filter.Eventually.of_forall hdom)
  simp only [Pi.add_apply] at h
  refine h.trans ?_
  have hAdd : (∫ y, 2*‖Q y‖+k*S y ∂μ) =
      (∫ y, 2*‖Q y‖ ∂μ)+(∫ y, k*S y ∂μ) :=
    integral_add ((hQlp.integrable (by norm_num)).norm.const_mul 2) (hSInt.const_mul k)
  rw [hAdd,integral_const_mul,integral_const_mul]
  calc
    _ ≤ 2*(Real.sqrt C/((n : ℝ)*η))+k*(15*s) :=
      add_le_add (mul_le_mul_of_nonneg_left hQ₁ (by norm_num)) (mul_le_mul_of_nonneg_left hS hK)
    _ ≤ 2*(Real.sqrt C/((n : ℝ)*η))+k*(15*(η^2/2)) := by
      gcongr
    _ = _ := by
      unfold k
      field_simp [hN.ne',hηpos.ne']
      <;> ring

end LevyProbe
