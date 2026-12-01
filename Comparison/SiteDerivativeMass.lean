module

public import Comparison.DerivativeMassIntegral
public import Comparison.SiteGaussianCutoff
public import Comparison.SiteTestPaths
public import Comparison.InterpolationObservable
import Comparison.CenteredSiteTerms
import Comparison.LabeledExpectation

/-! Conditional derivative-mass estimates for the two actual comparison starts. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- The one-site good event controls the whole interpolation and this
site's Gaussian increment. -/
def comparisonSiteBad {α : ℝ} (p : Cutoffs α) (law : EntryLaw α) {n m : ℕ}
    (E η : Fin m → ℝ) (ε : ℝ) (k : UpperIndex n) : Set (UpperEntries n × UpperEntries n) :=
  comparisonBad p law E η ((n : ℝ)^ε) ∪ {xw | (n : ℝ)^(-p.ρ) < |xw.2 k|}

theorem measurableSet_comparisonSiteBad {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
    {n m : ℕ} (E η : Fin m → ℝ) (ε : ℝ) (k : UpperIndex n) (hη : ∀ a, 0 < η a) :
    MeasurableSet (comparisonSiteBad p law E η ε k) :=
  (measurableSet_comparisonBad (n := n) p law E η hη _).union
    (measurableSet_lt measurable_const (show Measurable (fun xw : UpperEntries n × UpperEntries n =>
      |xw.2 k|) by fun_prop))

/-- The two independent starts have conditional test masses controlled
by the manuscript's interpolating derivative supremum and bad event. -/
theorem integral_comparisonSiteDerivativeMass_le {α : ℝ} (p : Cutoffs α)
    (m q θ : ℕ) (C₀ : ℝ) :
    ∃ C > (0 : ℝ), ∀ (law : EntryLaw α) {n d : ℕ} (hn : 0 < n) {γ : ℝ}
      (hγ : γ ∈ Icc (0 : ℝ) 1) (k : UpperIndex n) (label : UpperIndex n → Bool),
      0 < jointWithGOE law n (labelClass p label) →
      ∀ (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
        (ε J : ℝ), 0 ≤ J → 2*ε < p.ρ →
      (∀ a, (n : ℝ)^(-2 : ℝ) < η a) → θ+1+q ≤ d →
      C₀*ε+3 < (θ : ℝ)*(p.ρ-2*ε) → gaussianTime p law n ≤ 1 →
      4*(n : ℝ)^(-p.ρ)*(n : ℝ)^ε ≤ 1/2 →
      ∀ {F : (Fin m → ℝ) → ℝ}, ContDiff ℝ d F →
      (∀ l ≤ d, ∀ j : Fin l → Fin m, ∀ y : Fin m → ℝ,
        (∀ a, |y a| ≤ 2*(n : ℝ)^ε) → |coordinateDerivative F j y| ≤ (n : ℝ)^(C₀*ε)) →
      (∀ l ≤ d, ∀ j : Fin l → Fin m, ∀ y : Fin m → ℝ,
        (∀ a, |y a| ≤ 2*(n : ℝ)^2) → |coordinateDerivative F j y| ≤ (n : ℝ)^C₀) →
      let μ := conditionalLabelLaw p law label
      (∀ l ≤ d, ∀ b : Fin l → Fin m,
        (∫ xw, |coordinateDerivative F b (greenCoordinates p law E η proj i j γ xw)| ∂μ) ≤ J) →
      let testMass (X : (UpperEntries n × UpperEntries n) → UpperEntries n) :=
        fun xw => testDerivativeSum F q (projectedSiteCoordinates (X xw) k E η proj i j 0)
      let cap := C*(J+(n : ℝ)^(-3 : ℝ)+
        μ.real (comparisonBad p law E η ((n : ℝ)^ε))*(n : ℝ)^C₀)
      (∫ xw, testMass (fun y => removedSiteStart p law γ y k) xw ∂μ) ≤ cap ∧
      (∫ xw, testMass (fun y => largeSiteStart p law γ y k) xw ∂μ) ≤ cap := by
  obtain ⟨A,hA,hNear⟩ := testDerivativeSum_near_le m q θ 8 (by norm_num)
  obtain ⟨B,hB,hTail⟩ := measureReal_conditionalLabelLaw_goe_cutoff_le p (C₀+3)
  let P := ∑ l ∈ Finset.range (q+θ+1), (m : ℝ)^l
  let Q := ∑ l ∈ Finset.range (q+1), (m : ℝ)^l
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let C := 1+A*P+A+B*Q+Q
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro law n d hn γ hγ k label hp E η proj i j ε J hJ₀ hερ hη horder hdecay ht hsmall F hF hbox hlarge μ hJ
  let _ : IsProbabilityMeasure μ := conditionalLabelLaw_probability p law label hp
  let Ω := UpperEntries n × UpperEntries n
  let N := (n : ℝ)
  let W := N^ε
  let S := N^(-3 : ℝ)
  let L := N^C₀
  let G : Set Ω := comparisonBad p law E η W
  let bad := comparisonSiteBad p law E η ε k
  let orig (xw : Ω) := greenCoordinates p law E η proj i j γ xw
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hWh : 0 ≤ W := Real.rpow_nonneg hN₀.le _
  have hS : 0 ≤ S := Real.rpow_nonneg hN₀.le _
  have hL : 0 ≤ L := Real.rpow_nonneg hN₀.le _
  have hη₀ (a : Fin m) : 0 < η a := (Real.rpow_pos_of_pos hN₀ _).trans (hη a)
  have hη' (a : Fin m) : η a ≠ 0 := (hη₀ a).ne'
  have hd₀ : q+θ ≤ d := by omega
  have hd₁ : q ≤ d := by omega
  have hOrig : Measurable orig := measurable_greenCoordinates p law E η proj i j γ hη₀
  have hzero (x : UpperEntries n) : addAtSite x k 0 = x := by
    funext a
    simp [addAtSite]
  have horig (xw : Ω) :
      orig xw = projectedSiteCoordinates (interpolate p law γ xw) k E η proj i j 0 := by
    funext a
    simp only [orig, greenCoordinates, projectedSiteCoordinates, hzero]
  have hlarge' (X : Ω → UpperEntries n) (xw : Ω) (a : Fin m) :
      |projectedSiteCoordinates (X xw) k E η proj i j 0 a| ≤ 2*N^2 := by
    have h := abs_projectedSiteCoordinates_le_height_floor hn (X xw) k E η proj i j 0 hη a
    nlinarith only [h, sq_nonneg N]
  have hOrgLarge (xw : Ω) (a : Fin m) : |orig xw a| ≤ 2*N^2 := by
    rw [horig]
    exact hlarge' (interpolate p law γ) xw a
  have hI l (hl : l ≤ d) (b : Fin l → Fin m) :
      Integrable (fun xw => |coordinateDerivative F b (orig xw)|) μ :=
    integrable_abs_coordinateDerivative_of_bound hF hl b hOrig
      (fun xw => hlarge l hl b (orig xw) (hOrgLarge xw))
  have hIX : Integrable (fun xw => testDerivativeSum F (q+θ) (orig xw)) μ :=
    integrable_testDerivativeSum_of_bound hF hd₀ hOrig
      (fun l hl b xw => hlarge l (hl.trans hd₀) b (orig xw) (hOrgLarge xw))
  have hIJ : (∫ xw, testDerivativeSum F (q+θ) (orig xw) ∂μ) ≤ P*J :=
    integral_testDerivativeSum_le F orig (fun l hl => hI l (hl.trans hd₀))
      (fun l hl b => hJ l (hl.trans hd₀) b)
  have hbad : MeasurableSet bad := measurableSet_comparisonSiteBad p law E η ε k hη₀
  have hProb : μ.real bad ≤ μ.real G+B*N^(-(C₀+3)) :=
    (measureReal_union_le _ _).trans (add_le_add le_rfl (hTail hn law label k hp))
  have hDist : 8*N^(-p.ρ)*W^2 = 8*N^(2*ε-p.ρ) := by
    dsimp only [W]
    rw [mul_assoc, ← Real.rpow_natCast (N^ε) 2, ← Real.rpow_mul hN₀.le, ← Real.rpow_add hN₀]
    norm_num
    ring_nf
  have hOne (X : Ω → UpperEntries n) (hX : Measurable X)
      (hEntries : ∀ xw ∉ bad, ∀ a u v,
        ‖resolventEntry (addAtSite (X xw) k 0) u v (E a) (η a)‖ ≤ 2*W ∧
        ‖resolventEntry (addAtSite (X xw) k 0) u v (E a) (η a) -
          resolventEntry (interpolate p law γ xw) u v (E a) (η a)‖ ≤ 8*N^(2*ε-p.ρ)) :
      (∫ xw, testDerivativeSum F q (projectedSiteCoordinates (X xw) k E η proj i j 0) ∂μ) ≤
        C*(J+S+μ.real G*L) := by
    let y (xw : Ω) := projectedSiteCoordinates (X xw) k E η proj i j 0
    have hY : Measurable y := measurable_projectedSiteCoordinates_zero hX k E η proj i j hη'
    have hYI : Integrable (fun xw => testDerivativeSum F q (y xw)) μ :=
      integrable_testDerivativeSum_of_bound hF hd₁ hY
        (fun l hl b xw => hlarge l (hl.trans hd₁) b (y xw) (hlarge' X xw))
    have hcap (xw : Ω) : testDerivativeSum F q (y xw) ≤ Q*L :=
      testDerivativeSum_le_of_uniform F (y xw)
        (fun l hl b => hlarge l (hl.trans hd₁) b (y xw) (hlarge' X xw))
    have hNear' (xw : Ω) (hxw : xw ∉ bad) :
        testDerivativeSum F q (y xw) ≤ A*testDerivativeSum F (q+θ) (orig xw)+A*S := by
      have hcf := projectedSiteCoordinates_bounds (X xw) (interpolate p law γ xw)
        k E η proj i j 0 (2*W) (8*N^(2*ε-p.ρ)) (by positivity)
        (fun a => (hEntries xw hxw a (i a) (j a)).1)
        (fun a => (hEntries xw hxw a (i a) (j a)).2)
      have hor (a : Fin m) : |orig xw a| ≤ 2*W := by
        have hi := norm_interpolated_resolventEntry_le_of_notMem_comparisonBad
          (show xw ∉ G from fun h => hxw (Or.inl h)) a (i a) (j a) hγ
        unfold orig greenCoordinates
        split
        · exact (Complex.abs_im_le_norm _).trans (by linarith only [hi, hWh])
        · exact (Complex.abs_re_le_norm _).trans (by linarith only [hi, hWh])
      simpa only [mul_add] using hNear N ε p.ρ C₀ hN hερ horder hdecay hF
        (y xw) (orig xw) hcf.1 hor hcf.2 hbox
    have hPower : N^(-(C₀+3))*L = S := by
      dsimp only [L, S]
      rw [← Real.rpow_add hN₀, show -(C₀+3)+C₀ = -3 by ring]
    calc
      _ ≤ A*(∫ xw, testDerivativeSum F (q+θ) (orig xw) ∂μ)+A*S+μ.real bad*(Q*L) :=
        integral_nonneg_envelope_le hbad hIX hYI (fun _ => testDerivativeSum_nonneg ..)
          hA.le (mul_nonneg hA.le hS) hNear' (fun xw _ => hcap xw)
      _ ≤ A*(P*J)+A*S+(μ.real G+B*N^(-(C₀+3)))*(Q*L) := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hIJ hA.le) le_rfl)
        (mul_le_mul_of_nonneg_right hProb (mul_nonneg hQ hL))
      _ = (A*P)*J+(A+B*Q)*S+Q*(μ.real G*L) := by
        have h := congrArg (fun w : ℝ => B*Q*w) hPower
        linarith only [h, show (A*(P*J)+A*S+(μ.real G+B*N^(-(C₀+3)))*(Q*L)) -
          ((A*P)*J+(A+B*Q)*S+Q*(μ.real G*L)) =
          B*Q*(N^(-(C₀+3))*L)-B*Q*S by ring]
      _ ≤ _ := by
        rw [mul_add, mul_add]
        apply add_le_add (add_le_add _ _) _
        · exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith only [hA, hB, hQ]) hJ₀
        · exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith only [hA, hP, hQ]) hS
        · exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith only [hA,hP,hB,hQ])
            (mul_nonneg measureReal_nonneg hL)
  have hEntries (xw : Ω) (hxw : xw ∉ bad) (a : Fin m) := comparisonSitePath_entry_bounds p law hn hγ
    xw k (E a) (η a) W (hη' a) hWh ht
    (le_of_not_gt fun h => hxw (Or.inr h)) hsmall
    (fun u v => norm_interpolated_resolventEntry_le_of_notMem_comparisonBad
      (show xw ∉ G from fun h => hxw (Or.inl h)) a u v hγ)
  constructor
  · exact hOne _ (measurable_removed_site_start p law γ k) (fun xw hxw a u v =>
      ⟨((hEntries xw hxw a).1 0 left_mem_uIcc u v).1,
        ((hEntries xw hxw a).1 0 left_mem_uIcc u v).2.trans_eq hDist⟩)
  · exact hOne _ (measurable_large_site_start p law γ k) (fun xw hxw a u v =>
      ⟨((hEntries xw hxw a).2 0 left_mem_uIcc u v).1,
        ((hEntries xw hxw a).2 0 left_mem_uIcc u v).2.trans_eq hDist⟩)

end LevyProbe
