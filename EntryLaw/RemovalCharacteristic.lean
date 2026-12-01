module

public import EntryLaw.CategoryLaws
public import EntryLaw.RemovalCutoff
import EntryLaw.RemovalLaw
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Real characteristic decay of the symmetrically truncated entry law. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace LevyProbe

private theorem map_odd_has_map_neg_eq {μ : Measure ℝ} (hμ : μ.map Neg.neg = μ)
    {f : ℝ → ℝ} (hf : Measurable f) (hodd : ∀ x : ℝ, f (-x) = -f x) :
    (μ.map f).map Neg.neg = μ.map f := by
  rw [Measure.map_map measurable_neg hf]
  have h : Neg.neg ∘ f = f ∘ Neg.neg :=
    funext fun x => (hodd x).symm
  rw [h, ← Measure.map_map hf measurable_neg, hμ]

private theorem charFun_eq_real_cos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ.map Neg.neg = μ) (u : ℝ) :
    charFun μ u = ((∫ x : ℝ, Real.cos (u*x) ∂μ) : ℂ) := by
  rw [charFun_apply_real]
  simp_rw [← Complex.ofReal_mul]
  let f (x : ℝ) := Complex.exp (((u*x : ℝ) : ℂ) * Complex.I)
  change (∫ x, f x ∂μ) = _
  have hint : Integrable f μ := (integrable_const (1 : ℝ)).mono'
    (by dsimp [f]; fun_prop) (ae_of_all _ fun x => by
      exact (Complex.norm_exp_ofReal_mul_I (u*x)).le)
  rw [integral_complex_ofReal]
  apply Complex.ext
  · simpa only [f, RCLike.re_eq_complex_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re]
      using (integral_re hint).symm
  · have hs : (∫ x : ℝ, Real.sin (u*x) ∂μ) = 0 :=
      integral_eq_zero_of_map_neg hμ (by fun_prop) fun x => by simp [mul_neg, Real.sin_neg]
    simpa only [f, RCLike.im_eq_complex_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, hs]
      using (integral_im hint).symm

private theorem integrable_cos_mul_comp {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (u : ℝ) :
    Integrable (fun x => Real.cos (u * f x)) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (u*f x))

private theorem exists_pos_cosMean_near_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ d : ℝ, 0 < d ∧ ∀ u : ℝ, |u| < d → 0 < ∫ x, Real.cos (u*x) ∂μ := by
  let q (u : ℝ) := ∫ x : ℝ, Real.cos (u*x) ∂μ
  have hcont : Continuous q := by
    apply continuous_of_dominated (bound := fun _ => 1)
    · exact fun _ => by fun_prop
    · exact fun _ => ae_of_all _ fun _ => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _
    · exact integrable_const _
    · exact ae_of_all _ fun _ => by fun_prop
  have hzero : 0 < q 0 := by simp [q]
  have hp : {u : ℝ | 0 < q u} ∈ 𝓝 0 :=
    hcont.continuousAt.tendsto.eventually (eventually_gt_nhds hzero)
  obtain ⟨d, hd, hD⟩ := Metric.mem_nhds_iff.1 hp
  exact ⟨d, hd, fun u hu => hD (by simpa [Metric.mem_ball, Real.dist_eq] using hu)⟩

private theorem exists_smallAngle_tail_shell {α : ℝ} (hα : 0 < α) (law : EntryLaw α) :
    ∃ a c : ℝ, 0 < a ∧ a < 1 ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ a →
      c * t ^ α ≤ (scaledEntryLaw law 1).real {x | a / t ≤ |x| ∧ |x| < 1 / t} := by
  let μ := scaledEntryLaw law 1
  obtain ⟨c₁, c₂, hc₁, hc₂, htail⟩ := scaledEntryLaw_tail_bounds hα law
  let a := min (1 / 2) ((c₁ / (4 * c₂)) ^ (1 / α))
  have ha : 0 < a := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have ha₁ : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have haC : 2*c₂ ≤ c₁ / (2*a^α) := by
    have hpow : a^α ≤ c₁ / (4*c₂) := by
      calc
        a^α ≤ ((c₁ / (4*c₂)) ^ (1/α)) ^ α :=
          Real.rpow_le_rpow ha.le (min_le_right _ _) hα.le
        _ = _ := by
          have hb : 0 < c₁ / (4*c₂) := by positivity
          rw [← Real.rpow_mul hb.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (4*c₂)*a^α := by ring
      _ ≤ (4*c₂)*(c₁/(4*c₂)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by field_simp
  refine ⟨a, c₂, ha, ha₁, hc₂, ?_⟩
  intro t ht hta
  have haDiv : 1 ≤ a / t := (one_le_div ht).mpr hta
  have haDivPow : 1 ≤ (a / t)^α := Real.one_le_rpow haDiv hα.le
  have hlower : (2*c₂) * t^α ≤ μ.real {x | a / t ≤ |x|} := by
    have hh := (htail 1 (by decide) (a/t) (div_nonneg ha.le ht.le)).1
    norm_num only [Nat.cast_one, one_mul] at hh
    calc
      _ ≤ (c₁ / (2*a^α)) * t^α :=
        mul_le_mul_of_nonneg_right haC (Real.rpow_nonneg ht.le _)
      _ = c₁ / (2*(a/t)^α) := by
        rw [Real.div_rpow ha.le ht.le]
        field_simp [(Real.rpow_pos_of_pos ht _).ne', (Real.rpow_pos_of_pos ha _).ne']
      _ ≤ c₁ / ((a/t)^α + 1) :=
        div_le_div_of_nonneg_left hc₁.le (by positivity) (by linarith)
      _ ≤ _ := hh
  have hupper : μ.real {x | 1 / t ≤ |x|} ≤ c₂*t^α := by
    have hh := (htail 1 (by decide) (1/t) (div_nonneg zero_le_one ht.le)).2
    norm_num only [Nat.cast_one, one_mul] at hh
    calc
      _ ≤ _ := hh
      _ ≤ c₂ / (1/t)^α :=
        div_le_div_of_nonneg_left hc₂.le (Real.rpow_pos_of_pos (by positivity) _) (by linarith)
      _ = _ := by
        rw [Real.div_rpow zero_le_one ht.le, Real.one_rpow]
        field_simp [(Real.rpow_pos_of_pos ht _).ne']
  have heq : {x : ℝ | a/t ≤ |x| ∧ |x| < 1/t} =
      {x | a/t ≤ |x|} \ {x | 1/t ≤ |x|} := by ext; simp [not_le]
  rw [heq, measureReal_sdiff
    (fun x hx => (div_le_div_of_nonneg_right ha₁.le ht.le).trans (show 1 / t ≤ |x| from hx))
    (measurableSet_le measurable_const (by fun_prop))]
  linarith

/-- `exponentialexpectationx`: the retained raw entry has the stated characteristic
bound. The direct proof uses a cosine deficit on a retained angle shell. -/
theorem norm_charFun_raw_removedEntry_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (law : EntryLaw α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L u : ℝ, 1 ≤ L →
      ‖charFun ((scaledEntryLaw law 1).map (middlePart L)) u‖ ≤
        Real.exp (-c * |u| ^ α + C * L ^ (2 - α) * u^2) := by
  let μ := scaledEntryLaw law 1
  obtain ⟨a, b, ha, ha₁, hb, hShell⟩ := exists_smallAngle_tail_shell hα.1 law
  obtain ⟨δ, hδ, hNear⟩ := exists_pos_cosMean_near_zero μ
  let d := min a (δ / 2)
  let k := 1 - Real.cos a
  let c := k * b
  let C := c / d ^ (2 - α)
  have hd : 0 < d := lt_min ha (by positivity)
  have hda : d ≤ a := min_le_left _ _
  have hdδ : d < δ := (min_le_right _ _).trans_lt (by linarith)
  have hOnePi : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hk : 0 < k := by
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      ((ha₁.trans hOnePi).le) ha
    exact sub_pos.mpr (by simpa using hcos)
  have hc : 0 < c := mul_pos hk hb
  have hC : 0 < C := div_pos hc (Real.rpow_pos_of_pos hd _)
  refine ⟨c, C, hc, hC, ?_⟩
  intro L u hL
  let ν := μ.map (middlePart L)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hm : Measurable (middlePart L) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  change ‖charFun ν u‖ ≤ _
  by_cases hzero : u = 0
  · subst u
    simp [Real.zero_rpow hα.1.ne']
  let t := |u|
  have ht : 0 < t := abs_pos.mpr hzero
  by_cases hsmall : t * L ≤ d
  · have ht_d : t ≤ d := (le_mul_of_one_le_right ht.le hL).trans hsmall
    have ht_a : t ≤ a := ht_d.trans hda
    have hsym : ν.map Neg.neg = ν := map_odd_has_map_neg_eq
      (scaledEntryLaw_map_neg law 1) hm (fun x => by
        by_cases hx : L ≤ |x| <;> simp [middlePart, abs_neg, hx])
    have hchar :
        charFun ν u = ((∫ x : ℝ, Real.cos (u * middlePart L x) ∂μ) : ℂ) := by
      rw [charFun_eq_real_cos hsym, integral_map hm.aemeasurable (by fun_prop)]
    let g (x : ℝ) := Real.cos (u * middlePart L x)
    have hg : Integrable g μ := integrable_cos_mul_comp hm u
    have hpos : 0 ≤ ∫ x, g x ∂μ := by
      refine (hNear u (ht_d.trans_lt hdδ)).le.trans ?_
      apply integral_mono (integrable_cos_mul_comp measurable_id u) hg
      intro x
      dsimp only [g, id, middlePart]
      split
      · exact le_rfl
      · simpa only [mul_zero, Real.cos_zero] using Real.cos_le_one (u * x)
    let S : Set ℝ := {x | a/t ≤ |x| ∧ |x| < 1/t}
    have hS : MeasurableSet S := measurableSet_middleCutoff (a/t) (1/t)
    have hlower : b * t^α ≤ μ.real S := hShell t ht ht_a
    have hgap (x : ℝ) (hx : x ∈ S) : k ≤ 1 - g x := by
      have hret : L ≤ |x| :=
        ((le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hsmall.trans hda)).trans hx.1
      have hAngleLo : a ≤ |u*x| := by
        rw [abs_mul]
        simpa only [t, mul_comm] using (div_le_iff₀ ht).mp hx.1
      have hAngleHi : |u*x| ≤ Real.pi := by
        rw [abs_mul]
        have hlt : |x| * t < 1 := (lt_div_iff₀ ht).mp hx.2
        change t * |x| ≤ Real.pi
        rw [mul_comm t]
        exact hlt.le.trans hOnePi.le
      dsimp only [k, g]
      rw [middlePart, ite_eq_left hret, ← Real.cos_abs (u*x)]
      exact sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi ha.le hAngleHi hAngleLo) 1
    have hdef : c*t^α ≤ 1 - ∫ x, g x ∂μ := by
      have hInt : Integrable (fun x => 1 - g x) μ := (integrable_const 1).sub hg
      have hnneg : 0 ≤ᵐ[μ] fun x => 1 - g x :=
        ae_of_all _ fun x => sub_nonneg.mpr (Real.cos_le_one _)
      calc
        c*t^α = k * (b*t^α) := by dsimp only [c]; ring
        _ ≤ k * μ.real S := mul_le_mul_of_nonneg_left hlower hk.le
        _ = ∫ _x : ℝ in S, k ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in S, 1 - g x ∂μ :=
          setIntegral_mono_on (integrable_const _) hInt.integrableOn hS hgap
        _ ≤ ∫ x, 1 - g x ∂μ := setIntegral_le_integral hInt hnneg
        _ = _ := by rw [integral_sub (integrable_const _) hg]; simp
    have hnorm : ‖charFun ν u‖ = ∫ x, g x ∂μ := by
      rw [hchar, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    rw [hnorm]
    calc
      _ ≤ 1 - c*t^α := by linarith
      _ ≤ Real.exp (-c*t^α) := by
        simpa only [neg_mul, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-c*t^α)
      _ ≤ Real.exp (-c*|u|^α + C*L^(2-α)*u^2) :=
        Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  · have hdt : d ≤ t * L := (not_le.mp hsmall).le
    have hexp : 0 < 2 - α := sub_pos.mpr hα.2
    have hCscale : c ≤ C * (t * L) ^ (2 - α) := by
      calc
        c = C * d^(2-α) := by
          dsimp only [C]
          field_simp [(Real.rpow_pos_of_pos hd _).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hdt hexp.le) hC.le
    have hscale : L ^ (2 - α) * u^2 = t^α * (t * L)^(2-α) := by
      rw [Real.mul_rpow ht.le hLpos.le, ← mul_assoc, ← Real.rpow_add ht,
        show α + (2-α) = 2 by ring, Real.rpow_two]
      dsimp only [t]
      rw [sq_abs, mul_comm]
    have hcorr : c * t^α ≤ C * L^(2-α) * u^2 := by
      calc
        c * t^α ≤ (C * (t*L)^(2-α)) * t^α :=
          mul_le_mul_of_nonneg_right hCscale (Real.rpow_nonneg ht.le _)
        _ = C * (t^α * (t*L)^(2-α)) := by ring
        _ = _ := by rw [← hscale]; ring
    refine (norm_charFun_le_one u).trans ?_
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    change 0 ≤ -c*t^α + C*L^(2-α)*u^2
    linarith


/-- The threshold in the unscaled entry units used by Appendix B. -/
theorem norm_charFun_rawRemoval_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (u : ℝ), 0 < N →
      ‖charFun (law.joint.map (fun x => middlePart ((N : ℝ) ^ p.b) (x.1 + x.2))) u‖ ≤
        Real.exp (-c * |u| ^ α + C * (N : ℝ) ^ (p.b * (2 - α)) * u^2) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := norm_charFun_raw_removedEntry_le hα law
  refine ⟨c, C, hc, hC, fun N u hN => ?_⟩
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hL : 1 ≤ (N : ℝ) ^ p.b := Real.one_le_rpow (Nat.one_le_cast.mpr hN) p.b_pos.le
  have h := hbound _ u hL
  have hraw : scaledEntryLaw law 1 = law.joint.map (fun x => x.1 + x.2) := by
    simp [scaledEntryLaw]
  have hm : Measurable (middlePart ((N : ℝ) ^ p.b)) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  rw [hraw, Measure.map_map hm (by fun_prop), ← Real.rpow_mul hNreal.le] at h
  exact h

/-- The one-coordinate bound for the actual scaled marginal of the removal law. -/
theorem norm_charFun_scaledRemoval_le {α : ℝ} (hα : α ∈ Ioo 0 2)
    (p : RemovalCutoff α) (law : EntryLaw α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (u : ℝ), 0 < N →
      ‖charFun ((scaledEntryLaw law N).map (middlePart ((N : ℝ) ^ (-p.ν)))) u‖ ≤
        Real.exp (-c * |u| ^ α / (N : ℝ) + C * (N : ℝ) ^ (-1 - p.ν * (2 - α)) * u^2) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := norm_charFun_rawRemoval_le hα p law
  refine ⟨c, C, hc, hC, fun N u hN => ?_⟩
  let s := (N : ℝ) ^ (-1 / α)
  let R := (N : ℝ) ^ p.b
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs : 0 < s := Real.rpow_pos_of_pos hNreal _
  have hm : Measurable (middlePart ((N : ℝ) ^ (-p.ν))) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_id measurable_const
  have hscale : Measurable (fun x : ℝ × ℝ => s * (x.1 + x.2)) := by fun_prop
  have hraw : Measurable (fun x : ℝ × ℝ => middlePart R (x.1 + x.2)) := by
    unfold middlePart
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have heq : (scaledEntryLaw law N).map (middlePart ((N : ℝ) ^ (-p.ν))) =
      law.joint.map (fun x => s * middlePart R (x.1 + x.2)) := by
    unfold scaledEntryLaw
    simp only [Real.rpow_eq_pow]
    rw [Measure.map_map hm hscale]
    congr 1
    funext x
    exact scaled_retainedPart_eq_raw_retainedPart p N hN (x.1 + x.2)
  rw [heq, charFun_map_mul_comp hraw.aemeasurable]
  have h := hbound N (s * u) hN
  have hneg : |s * u| ^ α = |u| ^ α / (N : ℝ) := by
    rw [abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg u)]
    dsimp only [s]
    rw [← Real.rpow_mul hNreal.le, show (-1 / α) * α = -1 by field_simp [hα.1.ne'],
      Real.rpow_neg hNreal.le, Real.rpow_one]
    ring
  have hpos : (N : ℝ) ^ (p.b * (2 - α)) * (s*u)^2 =
      (N : ℝ) ^ (-1 - p.ν * (2 - α)) * u^2 := by
    rw [mul_pow, ← mul_assoc]
    dsimp only [s]
    rw [← Real.rpow_two, ← Real.rpow_mul hNreal.le, ← Real.rpow_add hNreal]
    congr 2
    rw [p.ν_eq]
    field_simp [hα.1.ne']
    ring
  refine h.trans_eq (congrArg Real.exp ?_)
  rw [hneg, mul_assoc C, hpos]
  ring

end LevyProbe
