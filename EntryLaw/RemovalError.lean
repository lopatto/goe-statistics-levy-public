module

public import EntryLaw.StableEntryTails
import Mathlib.MeasureTheory.Function.L2Space

/-! The coupled scalar errors when replacing a removal by its stable component. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LevyProbe

/-- The square of the scaled deformation has exactly the transported second moment. -/
theorem perturbationEntryValue_sq_integrable_and_integral {α : ℝ}
    (law : EntryLaw α) (n : ℕ) (hn : 0 < n) :
    Integrable (fun x => (perturbationEntryValue α n x)^2) law.joint ∧
      (∫ x, (perturbationEntryValue α n x)^2 ∂law.joint) =
        (n : ℝ)^(-2/α) * ∫ x, x.2^2 ∂law.joint := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hScale : ((n : ℝ)^(-1/α))^2 = (n : ℝ)^(-2/α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn'.le]
    congr 1
    ring
  simp only [perturbationEntryValue, mul_pow, hScale]
  exact ⟨law.secondMoment.const_mul _, integral_const_mul _ _⟩

/-- The stable square on the strict truncation satisfies the stated layer-cake bound. -/
theorem integral_stableEntryValue_trunc_sq_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ R : ℝ, 0 < R →
      (∫ x in {x | |stableEntryValue α n x| < R}, (stableEntryValue α n x)^2 ∂law.joint) ≤
        C / (n : ℝ) * R^(2-α) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  obtain ⟨C, hC, hTail⟩ := stableEntryValue_real_abs_ge_le hα law
  let d := 1 - α/2
  have hd : 0 < d := by dsimp only [d]; linarith [hα.2]
  refine ⟨C/d, div_pos hC hd, fun n hn R hR => ?_⟩
  let f := stableEntryValue α n
  let μ := law.joint.map f
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_stableEntryValue α n).aemeasurable).2 inferInstance
  have hf : Measurable f := measurable_stableEntryValue α n
  have hμTail (t : ℝ) (ht : 0 < t) : μ.real {y | t ≤ |y|} ≤ (C/(n : ℝ))/t^α := by
    rw [map_measureReal_apply hf (measurableSet_le measurable_const (by fun_prop)), div_div]
    exact hTail n hn t ht
  have hM := integral_abs_rpow_cutoff_le_of_tail (μ := μ) hα.1 hα.2 hR hμTail
  simp_rw [Real.rpow_two, sq_abs] at hM
  have hSet : MeasurableSet {y : ℝ | |y| < R} := measurableSet_lt (by fun_prop) measurable_const
  rw [setIntegral_map hSet (by fun_prop) hf.aemeasurable] at hM
  refine hM.trans_eq ?_
  dsimp only [d]
  ring

/-- The deletion changes the square by exactly the gated small-entry square.
The bound uses the full deformed law and its original strict deletion convention. -/
theorem integral_deformed_removal_sq_difference_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      Integrable (fun x => |(deformedEntryValue α n x)^2 - (removalEntryValue p n x)^2|) law.joint ∧
      (∫ x, |(deformedEntryValue α n x)^2 - (removalEntryValue p n x)^2| ∂law.joint) ≤
        C / (n : ℝ) * (n : ℝ)^(-p.ν * (2-α)) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  obtain ⟨_, C, _, _, hC, _, hMoment⟩ := scaledEntryLaw_truncated_rpow_bounds hα.1 hα.2 law
  refine ⟨C, hC, fun n hn => ?_⟩
  let R := (n : ℝ)^(-p.ν)
  let f := deformedEntryValue α n
  let S : Set (ℝ × ℝ) := {x | |f x| < R}
  have hS : MeasurableSet S := measurableSet_lt (by unfold f; fun_prop) measurable_const
  have hR : 0 < R := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have heq (x : ℝ × ℝ) :
      |(f x)^2 - (removalEntryValue p n x)^2| = S.indicator (fun y => (f y)^2) x := by
    by_cases hx : |f x| < R
    · rw [indicator_of_mem (show x ∈ S from hx)]
      change |(f x)^2 - (middlePart R (f x))^2| = (f x)^2
      rw [middlePart, ite_eq_right (not_le.mpr hx)]
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using abs_of_nonneg (sq_nonneg (f x))
    · rw [indicator_of_notMem (show x ∉ S from hx)]
      change |(f x)^2 - (middlePart R (f x))^2| = 0
      rw [middlePart, ite_eq_left (not_lt.mp hx), sub_self, abs_zero]
  have hI : Integrable (fun x => |(f x)^2 - (removalEntryValue p n x)^2|) law.joint := by
    simp_rw [heq]
    refine (integrable_const (R^2)).mono' (by fun_prop) ?_
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (show |f x| < R from hx).le _
      · rw [indicator_of_notMem hx, norm_zero]
        positivity
  refine ⟨hI, ?_⟩
  change (∫ x, |(f x)^2 - (removalEntryValue p n x)^2| ∂law.joint) ≤ _
  simp_rw [heq]
  rw [integral_indicator hS]
  have hM := (hMoment n hn R hR).1
  simp_rw [Real.rpow_two, sq_abs] at hM
  have hSet : MeasurableSet {y : ℝ | |y| < R} := measurableSet_lt (by fun_prop) measurable_const
  change (∫ y in {y | |y| < R}, y^2 ∂law.joint.map f) ≤ _ at hM
  rw [setIntegral_map hSet (by fun_prop) (measurable_deformedEntryValue α n).aemeasurable] at hM
  exact hM.trans_eq (by dsimp only [R]; rw [← Real.rpow_mul (Nat.cast_nonneg n)])

private theorem integrable_mul_abs_stableCut_perturbation {α : ℝ}
    (law : EntryLaw α) (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R) :
    let S : Set (ℝ × ℝ) := {x | |stableEntryValue α n x| < R}
    let f := S.indicator (fun x => |stableEntryValue α n x|)
    let g (x : ℝ × ℝ) := |perturbationEntryValue α n x|
    MemLp f 2 law.joint ∧ MemLp g 2 law.joint ∧
      Integrable (fun x => f x * g x) law.joint := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  let S : Set (ℝ × ℝ) := {x | |stableEntryValue α n x| < R}
  let f := S.indicator (fun x => |stableEntryValue α n x|)
  let g (x : ℝ × ℝ) := |perturbationEntryValue α n x|
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hfM : Measurable f :=
    (show Measurable (fun x : ℝ × ℝ => |stableEntryValue α n x|) by fun_prop).indicator hS
  have hfB (x : ℝ × ℝ) : ‖f x‖ ≤ R := by
    by_cases hx : x ∈ S
    · dsimp only [f]
      rw [indicator_of_mem hx, Real.norm_eq_abs, abs_abs]
      exact (show |stableEntryValue α n x| < R from hx).le
    · simp only [f, indicator_of_notMem hx, norm_zero]
      exact hR
  have hf : MemLp f 2 law.joint := MemLp.of_bound hfM.aestronglyMeasurable R (ae_of_all _ hfB)
  have hg : MemLp g 2 law.joint := by
    have hI := (perturbationEntryValue_sq_integrable_and_integral law n hn).1
    apply (memLp_two_iff_integrable_sq (by unfold g; fun_prop)).mpr
    simpa only [g, sq_abs] using hI
  refine ⟨hf, hg, ?_⟩
  have hgI : Integrable g law.joint := hg.integrable one_le_two
  refine (hgI.const_mul R).mono' (hfM.aestronglyMeasurable.mul hgI.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by
    rw [norm_mul, Real.norm_eq_abs (g x), abs_of_nonneg (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hfB x) (abs_nonneg _)


/-- The actual coupled replacement error, gated by the stable coordinate alone.
The mixed term uses Cauchy--Schwarz on the same pair, permitting dependence. -/
theorem integral_coupled_removal_sq_difference_trunc_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ Cs Cr : ℝ, 0 < Cs ∧ 0 < Cr ∧ ∀ (n : ℕ), 0 < n → ∀ R : ℝ, 0 < R →
      let S : Set (ℝ × ℝ) := {x | |stableEntryValue α n x| < R}
      let e := S.indicator (fun x => |(stableEntryValue α n x)^2 - (removalEntryValue p n x)^2|)
      let J := (n : ℝ)^(-2/α) * ∫ x, x.2^2 ∂law.joint
      Integrable e law.joint ∧
        (∫ x, e x ∂law.joint) ≤
          2 * Real.sqrt (Cs / (n : ℝ) * R^(2-α)) * Real.sqrt J + J +
            Cr / (n : ℝ) * (n : ℝ)^(-p.ν*(2-α)) := by
  let _ : IsProbabilityMeasure law.joint := law.probability
  obtain ⟨Cs, hs, hStable⟩ := integral_stableEntryValue_trunc_sq_le hα law
  obtain ⟨Cr, hr, hRemoval⟩ := integral_deformed_removal_sq_difference_le hα p law
  refine ⟨Cs, Cr, hs, hr, ?_⟩
  intro n hn R hR
  let Z := stableEntryValue α n
  let J := perturbationEntryValue α n
  let H := deformedEntryValue α n
  let X := removalEntryValue p n
  let S : Set (ℝ × ℝ) := {x | |Z x| < R}
  let e := S.indicator (fun x => |(Z x)^2 - (X x)^2|)
  let f := S.indicator (fun x => |Z x|)
  let g (x : ℝ × ℝ) := |J x|
  let rem (x : ℝ × ℝ) := |(H x)^2 - (X x)^2|
  let v := (n : ℝ)^(-2/α) * ∫ x, x.2^2 ∂law.joint
  change Integrable e law.joint ∧ (∫ x, e x ∂law.joint) ≤
    2 * Real.sqrt (Cs / (n : ℝ) * R^(2-α)) * Real.sqrt v + v +
      Cr / (n : ℝ) * (n : ℝ)^(-p.ν*(2-α))
  have hS : MeasurableSet S := measurableSet_lt (by unfold Z; fun_prop) measurable_const
  obtain ⟨hf, hg, hfg⟩ := integrable_mul_abs_stableCut_perturbation law n hn hR.le
  obtain ⟨hrem, hremBound⟩ := hRemoval n hn
  have hf₀ : 0 ≤ᵐ[law.joint] f := ae_of_all _ fun x => indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hg₀ : 0 ≤ᵐ[law.joint] g := ae_of_all _ fun x => abs_nonneg _
  have hGsq : (∫ x, (g x)^2 ∂law.joint) = v := by
    dsimp only [g, J]
    simp_rw [sq_abs]
    exact (perturbationEntryValue_sq_integrable_and_integral law n hn).2
  have hFsq : (∫ x, (f x)^2 ∂law.joint) ≤ Cs / (n : ℝ) * R^(2-α) := by
    have heq (x : ℝ × ℝ) : (f x)^2 = S.indicator (fun y => (Z y)^2) x := by
      by_cases hx : x ∈ S <;> simp [f, hx, sq_abs]
    simp_rw [heq]
    rw [integral_indicator hS]
    exact hStable n hn R hR
  have hCS : (∫ x, f x * g x ∂law.joint) ≤
      Real.sqrt (Cs / (n : ℝ) * R^(2-α)) * Real.sqrt v := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf₀ hg₀
      (by simpa using hf) (by simpa using hg)
    simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow, hGsq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hFsq) (Real.sqrt_nonneg _))
  have hPoint (x : ℝ × ℝ) : e x ≤ 2 * (f x * g x) + (g x)^2 + rem x := by
    by_cases hx : x ∈ S
    · have hMixed : |(Z x)^2 - (H x)^2| ≤ 2 * (|Z x| * |J x|) + |J x|^2 := by
        have hEq : (Z x)^2 - (H x)^2 = -(2 * Z x * J x) + -((J x)^2) := by
          rw [show H x = Z x + J x from deformedEntryValue_eq_add α n x]
          ring
        rw [hEq]
        refine (abs_add_le _ _).trans_eq ?_
        simp only [abs_neg, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
          abs_of_nonneg (sq_nonneg (J x)), sq_abs]
        ring
      have hTri := abs_sub_le ((Z x)^2) ((H x)^2) ((X x)^2)
      simpa only [e, f, indicator_of_mem hx, g, rem] using
        hTri.trans (add_le_add hMixed (le_refl _))
    · rw [show e x = 0 from indicator_of_notMem hx _]
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _) (abs_nonneg _)))
        (sq_nonneg _)) (abs_nonneg _)
  have hTwo : Integrable (fun x => 2 * (f x * g x)) law.joint := hfg.const_mul 2
  have hSq : Integrable (fun x => (g x)^2) law.joint := hg.integrable_sq
  have hrem' : Integrable rem law.joint := hrem
  have h12 : Integrable (fun x => 2 * (f x * g x) + (g x)^2) law.joint := hTwo.add hSq
  have hdom : Integrable (fun x => 2 * (f x * g x) + (g x)^2 + rem x) law.joint :=
    h12.add hrem'
  have heM : Measurable e := by
    dsimp only [e]
    exact (show Measurable (fun x => |(Z x)^2 - (X x)^2|) by unfold Z X; fun_prop).indicator hS
  have heI : Integrable e law.joint := hdom.mono' heM.aestronglyMeasurable <| ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _)]
    exact hPoint x
  refine ⟨heI, (integral_mono heI hdom hPoint).trans ?_⟩
  rw [integral_add h12 hrem', integral_add hTwo hSq, integral_const_mul, hGsq]
  exact add_le_add (add_le_add ((mul_le_mul_of_nonneg_left hCS (by norm_num)).trans_eq (by ring))
    (le_refl _)) hremBound


/-- `deltaomega`: the spare exponent for replacing a removed row by its stable part. -/
def removalComparisonExponent {α : ℝ} (p : RemovalCutoff α) : ℝ :=
  min (p.ν*(2-α)) (min ((1-α/2)*(1/α-1/4)) (α/4)) / 10

theorem removalComparisonExponent_pos {α : ℝ} (hα : α ∈ Ioo 0 2) (p : RemovalCutoff α) :
    0 < removalComparisonExponent p := by
  have hν : 0 < p.ν := p.ν_pos
  have hQuarter : 0 < 1/α - 1/4 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hα.1 (by linarith [hα.2]))
  exact div_pos (lt_min (mul_pos hν (sub_pos.mpr hα.2))
    (lt_min (mul_pos (by linarith [hα.2]) hQuarter) (div_pos hα.1 (by norm_num)))) (by norm_num)

theorem removalComparisonExponent_bounds {α : ℝ} (p : RemovalCutoff α) :
    10 * removalComparisonExponent p ≤ p.ν*(2-α) ∧
    10 * removalComparisonExponent p ≤ (1-α/2)*(1/α-1/4) ∧
    10 * removalComparisonExponent p ≤ α/4 := by
  let m := min (p.ν*(2-α)) (min ((1-α/2)*(1/α-1/4)) (α/4))
  have heq : 10 * removalComparisonExponent p = m := by
    change 10 * (m/10) = m
    ring
  rw [heq]
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- `siestimatesi`: the scalar error entering the stable-row replacement at the
manuscript's cutoff N to the one-quarter power. -/
theorem integral_coupled_removal_sq_difference_decay {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      let S : Set (ℝ × ℝ) := {x | |stableEntryValue α n x| < (n : ℝ)^(1/4 : ℝ)}
      let e := S.indicator (fun x => |(stableEntryValue α n x)^2 - (removalEntryValue p n x)^2|)
      Integrable e law.joint ∧
        (∫ x, e x ∂law.joint) ≤ C / (n : ℝ) * (n : ℝ)^(-10 * removalComparisonExponent p) := by
  obtain ⟨Cs, Cr, hCs, hCr, hBound⟩ := integral_coupled_removal_sq_difference_trunc_le hα p law
  let M := ∫ x, x.2^2 ∂law.joint
  let K := 2 * Real.sqrt Cs * Real.sqrt M
  let C := K + M + Cr
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hK : 0 ≤ K := by positivity
  have hC : 0 < C := by linarith
  refine ⟨C, hC, fun n hn => ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let q : ℝ := 1/4
  let v := (n : ℝ)^(-2/α) * M
  let γ := (1-α/2)*(1/α-1/4)
  let θ := removalComparisonExponent p
  obtain ⟨hθν, hθγ, _⟩ := removalComparisonExponent_bounds p
  obtain ⟨hI, hBound'⟩ := hBound n hn ((n : ℝ)^q) (Real.rpow_pos_of_pos hn' _)
  refine ⟨hI, hBound'.trans ?_⟩
  change 2 * Real.sqrt (Cs / (n : ℝ) * ((n : ℝ)^q)^(2-α)) * Real.sqrt v + v +
    Cr / (n : ℝ) * (n : ℝ)^(-p.ν*(2-α)) ≤ C / (n : ℝ) * (n : ℝ)^(-10 * θ)
  have hF₁ : Real.sqrt (Cs / (n : ℝ) * ((n : ℝ)^q)^(2-α)) =
      Real.sqrt Cs * (n : ℝ)^((-1+q*(2-α))/2) := by
    rw [← Real.rpow_mul hn'.le, div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc,
      ← Real.rpow_add hn', Real.sqrt_mul hCs.le, Real.sqrt_eq_rpow ((n : ℝ)^(-1+q*(2-α))),
      ← Real.rpow_mul hn'.le]
    congr 2
    ring
  have hF₂ : Real.sqrt v = Real.sqrt M * (n : ℝ)^(-1/α) := by
    dsimp only [v]
    rw [Real.sqrt_mul (Real.rpow_nonneg hn'.le _), Real.sqrt_eq_rpow ((n : ℝ)^(-2/α)),
      ← Real.rpow_mul hn'.le, mul_comm]
    congr 2
    ring
  have hMixed :
      2 * Real.sqrt (Cs / (n : ℝ) * ((n : ℝ)^q)^(2-α)) * Real.sqrt v =
        K * (n : ℝ)^(-1-γ) := by
    rw [hF₁, hF₂]
    calc
      _ = K * ((n : ℝ)^((-1+q*(2-α))/2) * (n : ℝ)^(-1/α)) := by dsimp only [K]; ring
      _ = _ := by
        rw [← Real.rpow_add hn']
        congr 2
        dsimp only [q, γ]
        field_simp [hα.1.ne']
        ring
  have hPerturbation : -2/α ≤ -1-γ := by
    have hs : 0 ≤ (1-α/2)*(1/α+1/4) :=
      mul_nonneg (by linarith [hα.2]) ((one_div_pos.mpr hα.1).le.trans (by linarith))
    have heq : (-1-γ) - (-2/α) = (1-α/2)*(1/α+1/4) := by
      dsimp only [γ]
      field_simp [hα.1.ne']
      ring
    linarith
  have hGamma : -1-γ ≤ -1-10*θ := by
    change 10*θ ≤ γ at hθγ
    linarith
  have hEta : -p.ν*(2-α) ≤ -10*θ := by
    change 10*θ ≤ p.ν*(2-α) at hθν
    linarith
  have hSep : (n : ℝ)^(-1-10*θ) = (1/(n : ℝ)) * (n : ℝ)^(-10*θ) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn']
    congr 1
    ring
  rw [hMixed]
  calc
    _ ≤ K * (n : ℝ)^(-1-10*θ) + M * (n : ℝ)^(-1-10*θ) +
        Cr / (n : ℝ) * (n : ℝ)^(-10*θ) := by
      apply add_le_add
      · apply add_le_add
        · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hGamma) hK
        · dsimp only [v]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn₁ (hPerturbation.trans hGamma)) hM
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hEta) (by positivity)
    _ = _ := by rw [hSep]; dsimp only [C]; ring

end LevyProbe
