module

public import Gaussian.ShortRangeWeightedMaximum
public import Gaussian.ShortRangeTimePrefix
public import Gaussian.ShortRangeCapRemoval

/-! Localizing the maximal weighted energy estimate without changing its constant. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ContDiff Interval NNReal Topology

namespace LevyProbe

private theorem abs_shortRangeCap_le_abs {C : ℝ} (hC : 0 ≤ C) (z : ℝ) :
    |shortRangeCap C z| ≤ |z| := by
  by_cases h : |z| ≤ C
  · exact (congrArg abs (shortRangeCap_eq_of_abs_le h)).le
  · exact (abs_shortRangeCap_le hC z).trans (le_of_not_ge h)

private theorem shortRangeCappedPrimitive_zero {Ω : Type*} {b C : ℝ}
    (hb : 0 ≤ b) (v : Ω → ℝ) (D : ℝ → Ω → ℝ) (w : Ω) :
    shortRangeCappedPrimitive b C v D 0 w = v w := by
  simp only [shortRangeCappedPrimitive,max_self,min_eq_right hb,intervalIntegral.integral_same,add_zero]

/-- The same maximal crossing bound applies to continuous, possibly unbounded
drifts. The proof caps the drifts and initial amplitudes at a deterministic level,
then exhausts the original safe event using compactness of each drift path. -/
theorem measure_shortRange_locallyBoundedWeightedPaths_safeCrossing_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ i, IsFilteredPreBrownianReal ℱ (B i) P)
    (hBA : ∀ t i, Measurable[ℱ t] (B i t))
    (hBC : ∀ᵐ w ∂P, ∀ i, Continuous (fun t : ℝ≥0 => B i t w))
    (T : ℝ≥0) (G : ℝ → Set Ω) (hG : ∀ s : ℝ≥0, MeasurableSet[ℱ s] (G s))
    (hOpen : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ G s})
    (x f d r : ℝ → ι → Ω → ℝ)
    (hx0 : ∀ i, Measurable[ℱ 0] (x 0 i))
    (hf0 : ∀ i, Measurable[ℱ 0] (f 0 i))
    (hdA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (d s i))
    (hrA : ∀ (s : ℝ≥0) i, Measurable[ℱ s] (r s i))
    (hdC : ∀ w i, Continuous (fun s => d s i w))
    (hrC : ∀ w i, Continuous (fun s => r s i w))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hg₀ : ∀ z, 0 ≤ g z)
    {M K σ q : ℝ} (hM : 1 ≤ M) (hK : 0 ≤ K) (hq : 0 < q)
    (hgB : ∀ z, |g z| ≤ M) (hg₁ : ∀ z, |deriv g z| ≤ M)
    (hg₂ : ∀ z, |deriv (deriv g) z| ≤ M) (hg₃ : ∀ z, |iteratedDeriv 3 g z| ≤ M)
    (hDF : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, ∀ i,
      f s i w = f 0 i w + ∫ u in (0:ℝ)..s, d u i w)
    (hDX : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, ∀ i,
      x s i w = x 0 i w + σ*(B i s.toNNReal w-B i 0 w) + ∫ u in (0:ℝ)..s, r u i w) :
    let E (s : ℝ) (w : Ω) := ∑ i, g (x s i w)*(f s i w)^2
    let drift (s : ℝ) (w : Ω) := ∑ i, (2*g (x s i w)*f s i w*d s i w +
      (f s i w)^2*(deriv g (x s i w)*r s i w + deriv (deriv g) (x s i w)*σ^2/2))
    Integrable (E 0) P →
    (∀ s ∈ Icc (0:ℝ) T, ∀ᵐ w ∂P, w ∈ G s → drift s w ≤ K*E s w) →
    P {w | (∀ s ∈ Icc (0:ℝ) T, w ∈ G s) ∧ ∃ s ∈ Icc (0:ℝ) T, q < E s w} ≤
      ENNReal.ofReal (Real.exp (K*(T:ℝ))*(∫ w, E 0 w ∂P)/q) := by
  classical
  intro E drift hEInt hDrift
  let Z (s : ℝ) (w : Ω) := ∑ i, (|d s i w|+|r s i w|+|f 0 i w|)
  let A : Set Ω := {w | (∀ s ∈ Icc (0:ℝ) T, w ∈ G s) ∧ ∃ s ∈ Icc (0:ℝ) T, q < E s w}
  have hZC (w : Ω) : Continuous (fun s => Z s w) := by
    exact continuous_finsetSum _ fun i _ => ((hdC w i).abs.add (hrC w i).abs).add continuous_const
  have hZA (s : ℝ≥0) : Measurable[ℱ s] (Z s) := by
    let _ : MeasurableSpace Ω := ℱ s
    apply Finset.measurable_fun_sum
    intro i _
    exact ((hdA s i).abs.add (hrA s i).abs).add
      ((hf0 i).mono (ℱ.mono (show (0:ℝ≥0) ≤ s from zero_le)) le_rfl).abs
  have hZi (s : ℝ) (i : ι) (w : Ω) : |d s i w|+|r s i w|+|f 0 i w| ≤ Z s w :=
    Finset.single_le_sum (f := fun j => |d s j w|+|r s j w|+|f 0 j w|)
      (fun j _ => add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
      (Finset.mem_univ i)
  change P A ≤ _
  apply measure_shortRange_crossing_le_remove_driftCaps (fun s (_ : Unit) w => Z s w) A
    (ae_of_all P fun w _ => (hZC w).continuousOn)
  intro n
  let C : ℝ := n
  have hC : 0 ≤ C := Nat.cast_nonneg n
  let H (s : ℝ) := G s ∩ shortRangePrefixGood Z C s
  have hHA (s : ℝ≥0) : MeasurableSet[ℱ s] (H s) :=
    (hG s).inter (measurableSet_shortRangePrefixGood ℱ Z C s
      (fun w => (hZC w).continuousOn) hZA)
  have hHO : ∀ᵐ w ∂P, IsOpen {s : ℝ | w ∉ H s} := by
    filter_upwards [hOpen] with w hg
    have he : {s : ℝ | w ∉ H s} = {s | w ∉ G s} ∪ {s | w ∉ shortRangePrefixGood Z C s} := by
      ext s
      simp only [H,mem_inter_iff,not_and_or,mem_union,mem_ofPred_eq]
    rw [he]
    exact hg.union (isOpen_shortRangePrefixBad Z C w (hZC w))
  let x₀ (i : ι) (w : Ω) := x 0 i w
  let f₀ (i : ι) (w : Ω) := shortRangeCap C (f 0 i w)
  let xh (s : ℝ) (i : ι) (w : Ω) :=
    shortRangeCappedPrimitive T C (x₀ i) (fun u => r u i) s w +
      σ*(B i s.toNNReal w-B i 0 w)
  let fh (s : ℝ) (i : ι) (w : Ω) :=
    shortRangeCappedPrimitive T C (f₀ i) (fun u => d u i) s w
  let dh (s : ℝ) (i : ι) (w : Ω) := shortRangeCap C (d s i w)
  let rh (s : ℝ) (i : ι) (w : Ω) := shortRangeCap C (r s i w)
  let Eh (s : ℝ) (w : Ω) := ∑ i, g (xh s i w)*(fh s i w)^2
  let W := max M (C+(T:ℝ)*C)
  have hW₁ : 1 ≤ W := hM.trans (le_max_left ..)
  have hCW : C ≤ W := (le_add_of_nonneg_right (mul_nonneg T.coe_nonneg hC)).trans (le_max_right ..)
  have hMW : M ≤ W := le_max_left ..
  have hf0A (i : ι) : Measurable[ℱ 0] (f₀ i) :=
    (continuous_shortRangeCap C).measurable.comp (hf0 i)
  have hfhA (s : ℝ≥0) (i : ι) : Measurable[ℱ s] (fh s i) :=
    measurable_shortRangeCappedPrimitive ℱ T s C (f₀ i) (fun u => d u i)
      (hf0A i) (fun w => hdC w i) (fun u => hdA u i)
  have hxhA (s : ℝ≥0) (i : ι) : Measurable[ℱ s] (xh s i) := by
    have h := measurable_shortRangeCappedPrimitive ℱ T s C (x₀ i) (fun u => r u i)
      (hx0 i) (fun w => hrC w i) (fun u => hrA u i)
    have hb0 := (hBA 0 i).mono (ℱ.mono (show (0:ℝ≥0) ≤ s from zero_le)) le_rfl
    let _ : MeasurableSpace Ω := ℱ s
    have hσ : Measurable (fun _ : Ω => σ) := measurable_const
    convert h.add (hσ.mul ((hBA s i).sub hb0)) using 1
    funext w
    simp only [xh,Real.toNNReal_coe,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  have hfhC (w : Ω) (i : ι) : Continuous (fun s => fh s i w) :=
    continuous_shortRangeCappedPrimitive T C (f₀ i) (fun u => d u i) w (hdC w i)
  have hxhC : ∀ᵐ w ∂P, ∀ i, Continuous (fun s => xh s i w) := by
    filter_upwards [hBC] with w hb
    intro i
    exact (continuous_shortRangeCappedPrimitive T C (x₀ i) (fun u => r u i) w (hrC w i)).add
      (continuous_const.mul (((hb i).comp continuous_real_toNNReal).sub continuous_const))
  have hfhB (s : ℝ) (i : ι) (w : Ω) : |fh s i w| ≤ W :=
    (abs_shortRangeCappedPrimitive_le T.coe_nonneg hC (f₀ i) (fun u => d u i) s w).trans
      ((add_le_add (abs_shortRangeCap_le hC _) le_rfl).trans (le_max_right ..))
  have hdhC (w : Ω) (i : ι) : Continuous (fun s => dh s i w) :=
    (continuous_shortRangeCap C).comp (hdC w i)
  have hrhC (w : Ω) (i : ι) : Continuous (fun s => rh s i w) :=
    (continuous_shortRangeCap C).comp (hrC w i)
  have hdhA (s : ℝ≥0) (i : ι) : Measurable[ℱ s] (dh s i) :=
    (continuous_shortRangeCap C).measurable.comp (hdA s i)
  have hrhA (s : ℝ≥0) (i : ι) : Measurable[ℱ s] (rh s i) :=
    (continuous_shortRangeCap C).measurable.comp (hrA s i)
  have hfhD (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T) (i : ι) :
      ∀ᵐ w ∂P, fh b i w-fh a i w = ∫ s in (a:ℝ)..b, dh s i w := by
    exact ae_of_all P fun w => shortRangeCappedPrimitive_sub a.coe_nonneg
      (NNReal.coe_le_coe.mpr hab) (NNReal.coe_le_coe.mpr hb) C
      (f₀ i) (fun u => d u i) w (hdC w i)
  have hxhD (a b : ℝ≥0) (hab : a ≤ b) (hb : b ≤ T) (i : ι) :
      ∀ᵐ w ∂P, xh b i w-xh a i w =
        σ*(B i b w-B i a w) + ∫ s in (a:ℝ)..b, rh s i w := by
    refine ae_of_all P fun w => ?_
    have h := shortRangeCappedPrimitive_sub a.coe_nonneg
      (NNReal.coe_le_coe.mpr hab) (NNReal.coe_le_coe.mpr hb) C
      (x₀ i) (fun u => r u i) w (hrC w i)
    simp only [xh,rh,Real.toNNReal_coe]
    linarith only [h]
  have hCaps (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) (w : Ω) (hw : w ∈ H s)
      (i : ι) (u : ℝ) (hu : u ∈ Icc 0 s) :
      |d u i w| ≤ C ∧ |r u i w| ≤ C ∧ |f 0 i w| ≤ C := by
    have hz : Z u w ≤ C := hw.2 u (by simpa only [max_eq_right hs.1] using hu)
    have h := (hZi u i w).trans hz
    exact ⟨by linarith only [h,abs_nonneg (r u i w),abs_nonneg (f 0 i w)],
      by linarith only [h,abs_nonneg (d u i w),abs_nonneg (f 0 i w)],
      by linarith only [h,abs_nonneg (d u i w),abs_nonneg (r u i w)]⟩
  have hAgree : ∀ᵐ w ∂P, ∀ s ∈ Icc (0:ℝ) T, w ∈ H s → ∀ i,
      xh s i w = x s i w ∧ fh s i w = f s i w ∧ dh s i w = d s i w ∧ rh s i w = r s i w := by
    filter_upwards [hDF,hDX] with w hfw hxw
    intro s hs hws i
    have hCap := hCaps s hs w hws i
    have he := hCap s ⟨hs.1,le_rfl⟩
    refine ⟨?_,?_,shortRangeCap_eq_of_abs_le he.1,shortRangeCap_eq_of_abs_le he.2.1⟩
    · unfold xh
      rw [shortRangeCappedPrimitive_eq_of_prefix hs _ _ w (fun u hu => (hCap u hu).2.1),hxw s hs i]
      unfold x₀
      ring
    · unfold fh
      rw [shortRangeCappedPrimitive_eq_of_prefix hs _ _ w (fun u hu => (hCap u hu).1),hfw s hs i]
      simp only [f₀,shortRangeCap_eq_of_abs_le he.2.2]
  have hMax := measure_shortRange_boundedWeightedPaths_safeCrossing_le hB T H hHA hHO
    xh fh dh rh hxhA hfhA hdhA hrhA hxhC (ae_of_all P hfhC) hdhC hrhC
    hg hg₀ hW₁ hK hq (fun z => (hgB z).trans hMW) (fun z => (hg₁ z).trans hMW)
    (fun z => (hg₂ z).trans hMW) (fun z => (hg₃ z).trans hMW) hfhB
    (ae_of_all P fun w i s _ => (abs_shortRangeCap_le hC _).trans hCW)
    (ae_of_all P fun w i s _ => (abs_shortRangeCap_le hC _).trans hCW) hfhD hxhD
    (fun s hs => by
      filter_upwards [hAgree,hDrift s hs] with w hEq hStep hw
      have h := hEq s hs hw
      have hx (i : ι) := (h i).1
      have hf (i : ι) := (h i).2.1
      have hd (i : ι) := (h i).2.2.1
      have hr (i : ι) := (h i).2.2.2
      simpa only [hx,hf,hd,hr] using hStep hw.1)
  have hInitX (i : ι) (w : Ω) : xh 0 i w = x 0 i w := by
    simp only [xh,shortRangeCappedPrimitive_zero T.coe_nonneg,Real.toNNReal_zero,sub_self,mul_zero,add_zero,x₀]
  have hInitF (i : ι) (w : Ω) : fh 0 i w = shortRangeCap C (f 0 i w) :=
    shortRangeCappedPrimitive_zero T.coe_nonneg _ _ w
  have hInitLe (w : Ω) : Eh 0 w ≤ E 0 w := by
    apply Finset.sum_le_sum
    intro i _
    rw [hInitX,hInitF]
    apply mul_le_mul_of_nonneg_left _ (hg₀ _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_shortRangeCap_le_abs hC (f 0 i w)) 2
  have hInitM : Measurable (Eh 0) := by
    apply Finset.measurable_fun_sum
    intro i _
    exact (hg.continuous.measurable.comp ((hxhA 0 i).mono (ℱ.le _) le_rfl)).mul
      (((hfhA 0 i).mono (ℱ.le _) le_rfl).pow_const 2)
  have hInitInt : Integrable (Eh 0) P :=
    hEInt.mono' hInitM.aestronglyMeasurable <| ae_of_all P fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hg₀ _) (sq_nonneg _))]
      exact hInitLe w
  have hInit := integral_mono hInitInt hEInt hInitLe
  have hCover : ∀ᵐ w ∂P,
      w ∈ A ∩ {w | ∀ i : Unit, ∀ s ∈ Icc (0:ℝ) T, |Z s w| ≤ (n:ℝ)} →
      w ∈ {w | (∀ s ∈ Icc (0:ℝ) T, w ∈ H s) ∧ ∃ s ∈ Icc (0:ℝ) T, q < Eh s w} := by
    filter_upwards [hAgree] with w hEq hw
    obtain ⟨⟨hSafe,s,hs,hCross⟩,hCap⟩ := hw
    have hSafe' (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : w ∈ H s := by
      refine ⟨hSafe s hs,?_⟩
      intro u hu
      rw [max_eq_right hs.1] at hu
      have huT : u ∈ Icc (0:ℝ) T := ⟨hu.1,hu.2.trans hs.2⟩
      exact (le_abs_self _).trans (hCap () u huT)
    refine ⟨hSafe',s,hs,?_⟩
    have h := hEq s hs (hSafe' s hs)
    have hx (i : ι) := (h i).1
    have hf (i : ι) := (h i).2.1
    simpa only [Eh,E,hx,hf] using hCross
  refine (measure_mono_ae hCover).trans (hMax.trans (ENNReal.ofReal_le_ofReal ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInit (Real.exp_nonneg _)) hq.le

end LevyProbe
