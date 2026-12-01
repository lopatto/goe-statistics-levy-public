module

public import Gaussian.DysonSolutionGraph
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Prod

/-! Product extension and the convex interpolation of ordered initial configurations. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- After adjoining an independent second sample, a function of the two starts remains
independent of the signal that was independent of the first start. -/
theorem indepFun_prodStarts_signal {Ω Ω' X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : Ω → X} {E : Ω' → Y} {C : Ω → Z} (hD : AEMeasurable D P)
    (hE : AEMeasurable E Q) (hC : AEMeasurable C P) (hI : IndepFun D C P) :
    IndepFun (fun p : Ω × Ω' => (D p.1,E p.2)) (fun p => C p.1) (P.prod Q) := by
  let U (ω : Ω) := (C ω,D ω)
  let F (p : Ω × Ω') := (D p.1,E p.2)
  let G (p : Ω × Ω') := C p.1
  have hU : AEMeasurable U P := hC.prodMk hD
  have hF : AEMeasurable F (P.prod Q) :=
    (hD.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
      (hE.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)
  have hG : AEMeasurable G (P.prod Q) :=
    hC.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving
  have hMap : P.map U = (P.map C).prod (P.map D) := hI.symm.map_prod_eq_prod_map_map hC hD
  have hProd : (P.prod Q).map F = (P.map D).prod (Q.map E) :=
    (Measure.map_prod_map_of_aemeasurable P Q hD hE).symm
  have hFirst : (P.prod Q).map G = P.map C := by
    change (P.prod Q).map (C ∘ Prod.fst) = _
    have he : (P.prod Q).map Prod.fst = P := measurePreserving_fst.map_eq
    calc
      _ = ((P.prod Q).map Prod.fst).map C :=
        (AEMeasurable.map_map_of_aemeasurable (he.symm ▸ hC) measurable_fst.aemeasurable).symm
      _ = _ := by rw [he]
  apply IndepFun.symm
  apply (indepFun_iff_map_prod_eq_prod_map_map hG hF).2
  let A := (MeasurableEquiv.prodAssoc : (Z × X) × Y ≃ᵐ Z × (X × Y))
  have hA : (P.prod Q).map (fun p => (G p,F p)) = ((P.map U).prod (Q.map E)).map A := by
    rw [Measure.map_prod_map_of_aemeasurable P Q hU hE]
    change _ = ((P.prod Q).map (fun p => ((U ∘ Prod.fst) p,(E ∘ Prod.snd) p))).map A
    rw [AEMeasurable.map_map_of_aemeasurable A.measurable.aemeasurable
      ((hU.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
        (hE.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving))]
    rfl
  rw [hA,hMap,hFirst,hProd]
  exact (measurePreserving_prodAssoc (P.map C) (P.map D) (Q.map E)).map_eq

/-- The interpolation of the two ordered initial configurations, with the first configuration
at label one and the second at label zero. -/
def dysonInterpolateInitial {n : ℕ} (α : ℝ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  α • x + (1-α) • y

theorem dysonInterpolateInitial_zero {n : ℕ} (x y : Fin n → ℝ) :
    dysonInterpolateInitial 0 x y = y := by simp [dysonInterpolateInitial]

theorem dysonInterpolateInitial_one {n : ℕ} (x y : Fin n → ℝ) :
    dysonInterpolateInitial 1 x y = x := by simp [dysonInterpolateInitial]

theorem continuous_dysonInterpolateInitial {n : ℕ} (α : ℝ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => dysonInterpolateInitial α p.1 p.2) :=
  (continuous_fst.const_smul α).add (continuous_snd.const_smul (1-α))

theorem strictMono_dysonInterpolateInitial {n : ℕ} {α : ℝ} (hα : α ∈ Icc 0 1)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    StrictMono (dysonInterpolateInitial α x y) := by
  intro i j hij
  have hxi := hx hij
  have hyi := hy hij
  change α*x i+(1-α)*y i < α*x j+(1-α)*y j
  rcases eq_or_lt_of_le hα.1 with e | h
  · simp only [← e,zero_mul,sub_zero,one_mul,zero_add]
    exact hyi
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi h)
      (mul_le_mul_of_nonneg_left hyi.le (sub_nonneg.2 hα.2))

end LevyProbe
