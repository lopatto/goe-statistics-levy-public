module

public import Comparison.SiteTestBox
public import Comparison.InterpolationEvent

/-! The good comparison event controls both Taylor segments with the
derivative mass at the corresponding independent start. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- A projected resolvent vector is measurable in a measurable random start
at a fixed nonzero height and fixed update. -/
theorem measurable_projectedSiteCoordinates_zero {Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} {X : Ω → UpperEntries n} (hX : Measurable X) (k : UpperIndex n)
    (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
    (hη : ∀ a, η a ≠ 0) :
    Measurable (fun ω => projectedSiteCoordinates (X ω) k E η proj i j 0) := by
  apply measurable_pi_iff.2
  intro a
  have hzero (x : UpperEntries n) : addAtSite x k 0 = x := by
    funext l
    simp [addAtSite]
  have hR := (continuous_resolventEntry (i a) (j a) (E a) (η a) (hη a)).measurable.comp hX
  cases hp : proj a
  · simpa only [projectedSiteCoordinates, hzero, hp, Bool.false_eq_true, if_false,
      Function.comp_def] using Complex.continuous_re.measurable.comp hR
  · simpa only [projectedSiteCoordinates, hzero, hp, if_true, Function.comp_def] using
      Complex.continuous_im.measurable.comp hR

/-- For either single-site replacement, every derivative on its Taylor
segment has the same good-event bound at the starting coordinate vector. -/
theorem comparisonSitePath_derivative_le (m q θ : ℕ) :
    ∃ C > (0 : ℝ), ∀ {α : ℝ} (p : Cutoffs α) (law : EntryLaw α)
      {n d : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
      (xw : UpperEntries n × UpperEntries n) (k : UpperIndex n)
      (E η : Fin m → ℝ) (proj : Fin m → Bool) (i j : Fin m → Fin n)
      (ε C₀ : ℝ), 0 ≤ ε → 2*ε < p.ρ → (∀ a, η a ≠ 0) →
      θ+1+q ≤ d → C₀*ε+3 < (θ : ℝ)*(p.ρ-2*ε) →
      gaussianTime p law n ≤ 1 → |xw.2 k| ≤ (n : ℝ)^(-p.ρ) →
      4*(n : ℝ)^(-p.ρ)*(n : ℝ)^ε ≤ 1/2 →
      xw ∉ comparisonBad p law E η ((n : ℝ)^ε) →
      ∀ {F : (Fin m → ℝ) → ℝ}, ContDiff ℝ d F →
      (∀ l ≤ d, ∀ j : Fin l → Fin m, ∀ y : Fin m → ℝ,
        (∀ a, |y a| ≤ 2*(n : ℝ)^ε) → |coordinateDerivative F j y| ≤ (n : ℝ)^(C₀*ε)) →
      let bound := fun (X : UpperEntries n) (b : ℝ) =>
        ∀ s ∈ uIcc 0 b,
          ‖iteratedDeriv q (F ∘ projectedSiteCoordinates X k E η proj i j) s‖ ≤
            C * (n : ℝ)^(2*ε*q) *
              (testDerivativeSum F (q+θ) (projectedSiteCoordinates X k E η proj i j 0) +
                (n : ℝ)^(-3 : ℝ))
      bound (removedSiteStart p law γ xw k) (siteGamma p law γ xw k) ∧
        bound (largeSiteStart p law γ xw k) (siteLambda p xw.1 k) := by
  obtain ⟨C, hC, hNear⟩ := norm_iteratedDeriv_siteTest_le_nearBox m q θ
  refine ⟨C,hC,?_⟩
  intro α p law n d hn γ hγ xw k E η proj i j ε C₀ hε₀ hερ hη horder hdecay ht hw hsmall hG F hF hbox
  let N := (n : ℝ)
  let x := interpolate p law γ xw
  let B := N^ε
  let D := 8*N^(2*ε-p.ρ)
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hB : 0 ≤ B := Real.rpow_nonneg hN₀.le _
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (Real.rpow_nonneg hN₀.le _)
  have hDb : 8*N^(-p.ρ)*B^2 = D := by
    dsimp only [B, D]
    rw [mul_assoc, ← Real.rpow_natCast (N^ε) 2, ← Real.rpow_mul hN₀.le,
      ← Real.rpow_add hN₀]
    norm_num
    ring_nf
  have hPath (a : Fin m) := comparisonSitePath_entry_bounds p law hn hγ xw k
    (E a) (η a) B (hη a) hB ht hw hsmall
    (fun u v => norm_interpolated_resolventEntry_le_of_notMem_comparisonBad hG a u v hγ)
  have hOne (X : UpperEntries n) (b : ℝ)
      (hEntries : ∀ s ∈ uIcc 0 b, ∀ a u v,
        ‖resolventEntry (addAtSite X k s) u v (E a) (η a)‖ ≤ 2*B ∧
        ‖resolventEntry (addAtSite X k s) u v (E a) (η a) -
          resolventEntry x u v (E a) (η a)‖ ≤ D)
      (s : ℝ) (hs : s ∈ uIcc 0 b) :
      ‖iteratedDeriv q (F ∘ projectedSiteCoordinates X k E η proj i j) s‖ ≤
        C * N^(2*ε*q) *
          (testDerivativeSum F (q+θ) (projectedSiteCoordinates X k E η proj i j 0) + N^(-3 : ℝ)) := by
    have hcoord (t : ℝ) (ht : t ∈ uIcc 0 b) :=
      projectedSiteCoordinates_bounds X x k E η proj i j t (2*B) D hD
        (fun a => (hEntries t ht a (i a) (j a)).1)
        (fun a => (hEntries t ht a (i a) (j a)).2)
    have hzero := hcoord 0 left_mem_uIcc
    have hscoord := hcoord s hs
    have hdist : ‖projectedSiteCoordinates X k E η proj i j s -
        projectedSiteCoordinates X k E η proj i j 0‖ ≤ 16*N^(2*ε-p.ρ) := by
      let base : Fin m → ℝ := fun a =>
        let z := resolventEntry x (i a) (j a) (E a) (η a)
        if proj a then z.im else z.re
      let y := projectedSiteCoordinates X k E η proj i j s
      let z := projectedSiteCoordinates X k E η proj i j 0
      change ‖y-z‖ ≤ _
      calc
        _ = ‖(y-base)-(z-base)‖ := by congr 1; abel
        _ ≤ D+D := norm_sub_le_of_le hscoord.2 hzero.2
        _ = _ := by dsimp [D]; ring
    exact hNear X k E η proj i j s N ε p.ρ C₀ hN hε₀ hερ hη horder hdecay hF hbox
      (fun a u v => (hEntries s hs a u v).1) _ hzero.1 hdist
  constructor
  · exact hOne _ _ fun s hs a u v => ⟨((hPath a).1 s hs u v).1,
      ((hPath a).1 s hs u v).2.trans_eq hDb⟩
  · exact hOne _ _ fun s hs a u v => ⟨((hPath a).2 s hs u v).1,
      ((hPath a).2 s hs u v).2.trans_eq hDb⟩

end LevyProbe
