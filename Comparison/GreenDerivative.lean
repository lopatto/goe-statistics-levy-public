module

public import Comparison.GvIntegration
public import Comparison.SiteDerivativeAssembly
import Comparison.SiteComparisonExpectation
import Comparison.SiteExceptionBudget
import Comparison.SiteMoments
import Comparison.SiteTaylorGlobal
import Comparison.ErrorAbsorption
import Comparison.LabeledExpectation
import EntryLaw.GaussianTime

/-! The Green comparison with the original conditional event and test boxes. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat

namespace LevyProbe

/-- Aggregate the exact three site contributions at the manuscript cutoffs. -/
theorem greenDerivativeEstimate : GreenDerivativeEstimate := by
  intro α p law m ha ha₂ _
  let ε := comparisonEpsilon p
  let ω := comparisonRate p
  have hα : α ∈ Ioo 0 2 := ⟨ha,ha₂⟩
  obtain ⟨_,_,hε,hεω,hερ,hωmargin,hmargin,_,_⟩ := comparisonExponents_bounds ha ha₂ p
  have hω : 0 < ω := hε.trans hεω
  have hω₁ : ω < 1 := by
    change 0 < ε at hε
    change ω+16*ε ≤ _ at hωmargin
    linarith only [hε,hωmargin,hmargin]
  refine ⟨ε,ω,hε,hω,fun C₀ _ => ?_⟩
  obtain ⟨θ,_,hθ⟩ := exists_comparisonTaylorOrder ha ha₂ p C₀
  refine ⟨2*θ+5,fun d hd => ?_⟩
  obtain ⟨Cgood,hCgood,hgood⟩ := comparisonSiteTaylor_good_bounds m θ
  obtain ⟨Cbad,hCbad,hbad⟩ := comparisonSiteTaylor_global_bounds m
  obtain ⟨Cmass,hCmass,hmass⟩ := integral_comparisonSiteDerivativeMass_le p m (4+θ) θ C₀
  obtain ⟨r,hr,Cexc,hCexc,hExc⟩ := comparisonSite_exceptional_budget p C₀
  obtain ⟨C₄,C₂,hC₄,hC₂,nMom,hMom⟩ := comparisonSiteMoment_bounds hα p law
  obtain ⟨_,Ct,_,hCt,nTime,hTime⟩ := gaussianTime_bounds hα p law
  have hscale := eventually_siteReplacement_scales hα p law (show ε < p.ρ by linarith only [hε,hερ])
  obtain ⟨nScale,hnScale⟩ := eventually_atTop.1 hscale
  let K := 96*Cgood*(Cmass+1)*(C₄+C₂+1)+4
  let A := 2*(1+Ct^2+2*Ct)
  let B := Cbad*Cexc
  let C := 18+K*(A+B)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := mul_nonneg hCbad.le hCexc.le
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,max nMom (max nTime nScale),?_⟩
  intro n hn hnpos E η F proj label hη hF hbox hlarge hlabel hp
  intro μ coords bad J hJ₀ hJ i j γ hγ
  let _ : IsProbabilityMeasure μ := conditionalLabelLaw_probability p law label hp
  let N := (n : ℝ)
  have hN₀ : 0 < N := Nat.cast_pos.mpr hnpos
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hη₀ (a : Fin m) : 0 < η a := (Real.rpow_pos_of_pos hN₀ _).trans (hη a)
  have hη' (a : Fin m) : η a ≠ 0 := (hη₀ a).ne'
  have hγ' : γ ∈ Icc (0 : ℝ) 1 := ⟨hγ.1.le,hγ.2.le⟩
  have ht := hnScale n (by omega)
  have hUpper := (hTime n (by omega) hnpos).2
  have hMomₙ := hMom n (by omega) hnpos
  let Q := μ.real bad
  let S := N^(-3 : ℝ)
  let M := J+S+Q*N^C₀
  let T := B*(Q*N^(C₀+16)+N^(-6 : ℝ))
  have hQ : 0 ≤ Q := measureReal_nonneg
  have hS : 0 ≤ S := Real.rpow_nonneg hN₀.le _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hSM : S ≤ M := by
    have h := mul_nonneg hQ (Real.rpow_nonneg hN₀.le C₀)
    dsimp [M]
    linarith only [hJ₀,h]
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast (show 1 ≤ d by omega))
  have hF₃ : ContDiff ℝ 3 F := hF.of_le (by exact_mod_cast (show 3 ≤ d by omega))
  have hcount : (symmetricLabelCount label : ℝ) ≤ N^(1+α*p.ρ+ε) := hlabel
  have hSum := abs_conditionalGreenDerivative_of_siteBounds hα hnpos p law label hp
    E η proj i j hη₀ hγ hF₁ hCt.le hK hM hT hUpper hcount
  refine (hSum ?_).trans ?_
  · intro k
    let At (X : UpperEntries n) := projectedSiteCoordinates X k E η proj i j 0
    let weight (X : UpperEntries n) := testDerivativeSum F (4+θ) (At X)+S
    let badk := comparisonSiteBad p law E η ε k
    have hbadk : MeasurableSet badk := measurableSet_comparisonSiteBad p law E η ε k hη₀
    have hAt : Measurable At := measurable_projectedSiteCoordinates_zero measurable_id k E η proj i j hη'
    have hw : Measurable weight :=
      ((measurable_testDerivativeSum hF (by omega : 4+θ ≤ d)).comp hAt).add measurable_const
    have hw₀ (X : UpperEntries n) : 0 ≤ weight X :=
      add_nonneg (testDerivativeSum_nonneg ..) hS
    have hXcap (X : UpperEntries n) (a : Fin m) : |At X a| ≤ 2*N^2 := by
      have h := abs_projectedSiteCoordinates_le_height_floor hnpos X k E η proj i j 0 hη a
      nlinarith only [h,sq_nonneg N]
    have hwcap (X : UpperEntries n) : weight X ≤
        (∑ l ∈ Finset.range (4+θ+1), (m : ℝ)^l)*N^C₀+S :=
      add_le_add (testDerivativeSum_le_of_uniform F (At X)
        (fun l hl b => hlarge l (by omega) b (At X) (hXcap X))) le_rfl
    have hiMass {X : (UpperEntries n × UpperEntries n) → UpperEntries n}
        (hX : Measurable X) :
        Integrable (fun xw => testDerivativeSum F (4+θ) (At (X xw))) μ :=
      integrable_testDerivativeSum_of_bound hF (by omega : 4+θ ≤ d) (hAt.comp hX)
        (fun l hl b xw => hlarge l (by omega) b _ (hXcap (X xw)))
    have hInt {X : (UpperEntries n × UpperEntries n) → UpperEntries n}
        (hX : Measurable X)
        (hXmass : (∫ xw, testDerivativeSum F (4+θ) (At (X xw)) ∂μ) ≤ Cmass*M) :
        (∫ xw, weight (X xw) ∂μ) ≤ (Cmass+1)*M := by
      change (∫ xw, testDerivativeSum F (4+θ) (At (X xw))+S ∂μ) ≤ _
      rw [show (∫ xw, testDerivativeSum F (4+θ) (At (X xw))+S ∂μ) =
          (∫ xw, testDerivativeSum F (4+θ) (At (X xw)) ∂μ)+(∫ _ : UpperEntries n × UpperEntries n, S ∂μ)
          from integral_add (hiMass hX) (integrable_const S),
        integral_const, probReal_univ, one_smul, add_mul, one_mul]
      exact add_le_add hXmass hSM
    obtain ⟨hMR,hMU⟩ := hmass law hnpos hγ' k label hp E η proj i j ε J hJ₀ hερ hη
      (by omega) hθ ht.1 ht.2 hF hbox hlarge (fun l hl b => hJ l hl b i j γ hγ')
    have hbadBudget := hExc law hnpos label k hp E η ε Cbad hCbad.le
    have hSite := abs_integral_siteTaylor_of_good_bad hnpos p law label hp E η proj i j hη₀
      k hγ' ht.1 hF₃ ε hw hw₀ hwcap hCgood.le (by positivity : 0 ≤ Cmass+1)
      hC₄.le hC₂.le hM (show 0 ≤ Cbad*N^(C₀+16) by positivity) hbadk hr
      hMomₙ.1 (hMomₙ.2 label k hp)
      (hInt (measurable_removed_site_start p law γ k) hMR)
      (hInt (measurable_large_site_start p law γ k) hMU)
      (fun xw hx => by
        have h := hgood p law hnpos hγ' xw k E η proj i j ε C₀ hε.le hερ hη'
          (by omega) hθ ht.1 ht.2 hx hF hbox
        simpa only [Real.norm_eq_abs, mul_assoc, weight, At, S, N] using
          And.intro h.1 (And.intro h.2.2 h.2.1))
      (fun xw _ => by
        have h := hbad p law hnpos hγ' xw k E η proj i j C₀ hη (by omega) ht.1 hF hlarge
        simpa only [Real.norm_eq_abs, N] using And.intro h.1 (And.intro h.2.2 h.2.1))
    refine hSite.trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hbadBudget) hK
  · apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    let D := C₀+22
    have hTail : N^(C₀+16)*N^(-D) = N^(-6 : ℝ) := by
      rw [← Real.rpow_add hN₀]
      congr 1
      dsimp [D]
      ring
    have hTEq : T = B*N^(C₀+16)*(Q+N^(-D)) := by
      calc
        _ = B*(Q*N^(C₀+16)+N^(C₀+16)*N^(-D)) := by rw [hTail]
        _ = _ := by ring
    have hAbsorb := comparison_absorb_summed_errors hnpos hω.le (by norm_num : (0:ℝ) ≤ 16)
      (D := D) (show C₀+16+2+ω ≤ D by dsimp [D]; linarith only [hω₁])
      hA hB hJ₀ hQ
    have h₁ : A*N^(-ω)*M + N^2*T ≤ (A+B)*(N^(-ω)*(J+1)+Q*N^(C₀+18)) := by
      rw [hTEq]
      simpa only [mul_left_comm, mul_assoc, M, S, show C₀+16+2 = C₀+18 by ring] using hAbsorb
    have hC₁ : K*(A+B) ≤ C := le_add_of_nonneg_left (by norm_num)
    have hC₂ : 18 ≤ C := le_add_of_nonneg_right (mul_nonneg hK (add_nonneg hA hB))
    have hExp : N^(C₀+18) ≤ N^(C+C₀) := Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hC₂])
    calc
      _ ≤ K*((A+B)*(N^(-ω)*(J+1)+Q*N^(C₀+18))) := mul_le_mul_of_nonneg_left h₁ hK
      _ ≤ C*(N^(-ω)*(J+1)+Q*N^(C+C₀)) := by
        rw [← mul_assoc]
        exact mul_le_mul hC₁ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hExp hQ))
          (by positivity) hC.le

/-- Conditional Green-function comparison, including the interpolation endpoints. -/
theorem greenComparison : GreenComparison :=
  greenComparison_of_derivativeEstimate greenDerivativeEstimate

end LevyProbe
