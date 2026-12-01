module

public import Gaussian.DysonWindowIndependentStart
public import Gaussian.GOEOrderedAffine

/-! Retained-start endpoint laws respect the exact affine change of spectral coordinates. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace LevyProbe

/-- The Gaussian endpoint law with its initial array retained transforms
under increasing affine coordinates, with the exact square dilation of variance time. -/
theorem hasLaw_dyson_joint_endpoint_affine {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d X : Ω → Fin n → ℝ} {t : ℝ}
    (hLaw : HasLaw (fun p => (d p,X p))
      (((P.map d).prod (goe n)).map (fun p : (Fin n → ℝ) × UpperEntries n =>
        (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t • p.2)))) P)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    let R (q : Fin n → ℝ) := a • q+(fun _ => b)
    HasLaw (fun p => (R (d p),R (X p)))
      (((P.map (R ∘ d)).prod (goe n)).map (fun p : (Fin n → ℝ) × UpperEntries n =>
        (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt (a^2*t) • p.2)))) P := by
  intro R
  let V := Fin n → ℝ
  let K (v : ℝ) (p : V × UpperEntries n) :=
    (p.1,ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt v • p.2))
  let A (p : V × V) := (R p.1,R p.2)
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hA : Measurable A := (hR.comp measurable_fst).prodMk (hR.comp measurable_snd)
  have hD : Measurable (diagonalEntries (n:=n)) := by
    apply Measurable.of_eval
    intro i
    unfold diagonalEntries
    split_ifs <;> fun_prop
  have hEig := (continuous_ascendingGOEEigenvalues n).measurable
  have hK (v : ℝ) : Measurable (K v) := by
    refine measurable_fst.prodMk (hEig.comp ((hD.comp measurable_fst).add ?_))
    exact (Measurable.of_eval fun k => (measurable_pi_apply k).const_mul _).comp measurable_snd
  have hPoint : A ∘ K t = K (a^2*t) ∘ Prod.map R id := by
    funext p
    have hM : a • (diagonalEntries p.1+Real.sqrt t • p.2)+diagonalEntries (fun _ => b) =
        diagonalEntries (R p.1)+Real.sqrt (a^2*t) • p.2 := by
      dsimp [R]
      rw [diagonalEntries_add,diagonalEntries_smul,smul_add,smul_smul,
        Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]
      abel
    have hEq : R (ascendingGOEEigenvalue (diagonalEntries p.1+Real.sqrt t • p.2)) =
        ascendingGOEEigenvalue (diagonalEntries (R p.1)+Real.sqrt (a^2*t) • p.2) := by
      calc
        _ = ascendingGOEEigenvalue (a • (diagonalEntries p.1+Real.sqrt t • p.2)+
            diagonalEntries (fun _ => b)) := (ascendingGOEEigenvalue_affine _ ha b).symm
        _ = _ := congrArg ascendingGOEEigenvalue hM
    exact congrArg (Prod.mk (R p.1)) hEq
  have hd : AEMeasurable d P := hLaw.aemeasurable.fst
  have hPush : ((((P.map d).prod (goe n)).map (K t)).map A) =
      (((P.map (R ∘ d)).prod (goe n)).map (K (a^2*t))) := by
    rw [Measure.map_map hA (hK t),hPoint,← Measure.map_map (hK (a^2*t)) (hR.prodMap measurable_id),
      ← Measure.map_prod_map (P.map d) (goe n) hR measurable_id,Measure.map_id,
      AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hd]
  have H := (hasLaw_map hA.aemeasurable).comp hLaw
  exact ⟨H.aemeasurable,H.map_eq.trans hPush⟩

end LevyProbe
