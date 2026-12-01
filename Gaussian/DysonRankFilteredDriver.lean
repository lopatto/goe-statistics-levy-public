module

public import Gaussian.DysonPastAugmentation
public import Gaussian.MatrixBrownianRankDriverAdapted

/-! The normalized common rank driver is Brownian for the augmented matrix and GOE history. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace LevyProbe

/-- Original matrix history through shifted time `r`, with the independent GOE sample. -/
def dysonRankProductPast {Ω : Type*} {n : ℕ} (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ)
    (x : UpperEntries n) (s r : ℝ≥0) (p : Ω × UpperEntries n) :
    MatrixBrownianPast n (s+r) × UpperEntries n :=
  ((fun v => matrixBrownian 1 n ((symmetricFill x).map Complex.ofReal) B v p.1),p.2)

theorem dysonRankProductPast_eq_restrict {Ω : Type*} {n : ℕ}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (x : UpperEntries n) (s : ℝ≥0) {r u : ℝ≥0} (h : r ≤ u) :
    dysonRankProductPast B x s r = (fun p =>
      (matrixBrownianRestrictPast (n:=n) (add_le_add_right h s) p.1,p.2)) ∘ dysonRankProductPast B x s u := rfl

/-- The raw past grows by restriction of the full matrix history. -/
theorem monotone_dysonRankProductPast_comap {Ω : Type*} {n : ℕ}
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (x : UpperEntries n) (s : ℝ≥0) :
    Monotone (fun r => MeasurableSpace.comap (dysonRankProductPast B x s r) inferInstance) := by
  intro r u h E hE
  obtain ⟨D,hD,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  let R : MatrixBrownianPast n (s+u) × UpperEntries n → MatrixBrownianPast n (s+r) × UpperEntries n :=
    fun p => (matrixBrownianRestrictPast (n:=n) (add_le_add_right h s) p.1,p.2)
  have hR : Measurable R := ((measurable_matrixBrownianRestrictPast _).comp measurable_fst).prodMk measurable_snd
  exact MeasurableSpace.measurableSet_comap.mpr ⟨R ⁻¹' D,hR hD,(congrArg (fun f => f ⁻¹' D)
    (dysonRankProductPast_eq_restrict B x s h)).symm⟩

/-- Augment the filtration on the actual original matrix and independent GOE product. -/
def dysonRankProductFiltration {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (x : UpperEntries n) (s : ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × UpperEntries n)) :=
  dysonAugmentedFiltration (P.prod (goe n)) (fun r =>
    MeasurableSpace.comap (dysonRankProductPast B x s r) inferInstance)
    (monotone_dysonRankProductPast_comap B x s)

/-- A measurable observation with an a.e. past factor is measurable in the corresponding
augmented matrix filtration. -/
theorem measurable_dysonRankProductFiltration_of_pastFactor {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] {n : ℕ} {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    {x : UpperEntries n} {s r : ℝ≥0} {f : Ω × UpperEntries n → A}
    {F : MatrixBrownianPast n (s+r) × UpperEntries n → A}
    (hf : Measurable f) (hF : Measurable F) (hEq : f =ᵐ[P.prod (goe n)] F ∘ dysonRankProductPast B x s r) :
    Measurable[dysonRankProductFiltration P B x s r] f := by
  apply measurable_dysonAugmentedPast_of_aeEq hf _ hEq
  intro E hE
  exact MeasurableSpace.measurableSet_comap.mpr ⟨F ⁻¹' E,hF hE,rfl⟩

/-- Each measurable standard rank driver is pre-Brownian in the same augmented history. -/
theorem isFilteredPreBrownianReal_dysonRankProductDriver {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (x : UpperEntries n) {s : ℝ≥0} (hs : 0 < s) {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hWM : ∀ i t, Measurable (W i t)) (hW0 : ∀ i, W i 0 =ᵐ[P] 0)
    (hMod : ∀ t i, (fun w => Real.sqrt ((n:ℝ)/2)*
      matrixBrownianRankEndpointProcess hB hInd x hs t w i) =ᵐ[P] W i t) (i : Fin n) :
    IsFilteredPreBrownianReal (dysonRankProductFiltration P B x s)
      (fun t (p : Ω × UpperEntries n) => W i t p.1) (P.prod (goe n)) := by
  let P' := P.prod (goe n)
  let ℱ := dysonRankProductFiltration P B x s
  let Y (t : ℝ≥0) (p : Ω × UpperEntries n) := W i t p.1
  have hPr : MeasurePreserving (Prod.fst : Ω × UpperEntries n → Ω) P' P := measurePreserving_fst
  have hY : Adapted ℱ Y := by
    intro t
    obtain ⟨F,hF,hEq⟩ := exists_matrixBrownianRankEndpointProcess_pastFactor hB hInd x hs (le_refl t) i
    let G (p : MatrixBrownianPast n (s+t) × UpperEntries n) := Real.sqrt ((n:ℝ)/2)*F p.1
    have hG : Measurable G := (hF.comp measurable_fst).const_mul _
    apply measurable_dysonRankProductFiltration_of_pastFactor ((hWM i t).comp measurable_fst) hG
    filter_upwards [hPr.quasiMeasurePreserving.ae hEq,hPr.quasiMeasurePreserving.ae (hMod t i)] with p hp hq
    change W i t p.1 = G (dysonRankProductPast B x s t p)
    rw [← hq]
    exact congrArg (fun y : ℝ => Real.sqrt ((n:ℝ)/2)*y) hp
  have hIncr {u v : ℝ≥0} (huv : u ≤ v) : HasLaw (Y v-Y u) (gaussianReal 0 (v-u)) P' ∧
      Indep (.comap (Y v-Y u) inferInstance) (ℱ u) P' := by
    let e : Fin 1 ↪ Fin n := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
    obtain ⟨hLaw,hI⟩ := hasLaw_indepFun_matrixBrownianProductPast_clusterIncrement hB hInd x hs hMod huv e 1
    have hScalar := hasLaw_centeredGaussianVec_eval hLaw (0:Fin 1)
    have hIndep := (hI.comp measurable_id (measurable_pi_apply (0:Fin 1))).symm
    have hVar : (⟨(1:ℝ)^2*((v-u:ℝ≥0):ℝ),by positivity⟩ : ℝ≥0) = v-u :=
      NNReal.eq (by change (1:ℝ)^2*((v-u:ℝ≥0):ℝ) = _; rw [one_pow,one_mul])
    constructor
    · change HasLaw (fun p => 1*(W i v p.1-W i u p.1))
        (gaussianReal 0 ⟨(1:ℝ)^2*((v-u:ℝ≥0):ℝ),by positivity⟩) P' at hScalar
      rw [hVar] at hScalar
      simpa only [one_mul,Y,Pi.sub_def] using hScalar
    · apply indep_dysonAugmentedPast_right
      change IndepFun (fun p => 1*(W i v p.1-W i u p.1)) (dysonRankProductPast B x s u) P' at hIndep
      exact (IndepFun_iff_Indep _ _ _).mp (by simpa only [one_mul,Y,Pi.sub_def] using hIndep)
  apply hY.isFilteredPreBrownianReal
  · exact hPr.quasiMeasurePreserving.ae (hW0 i)
  · exact fun _ _ h => (hIncr h).1
  · exact fun _ _ h => (hIncr h).2

end LevyProbe
