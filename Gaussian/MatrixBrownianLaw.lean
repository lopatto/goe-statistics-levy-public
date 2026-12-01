module

public import Gaussian.GOERotatedNoise
public import Gaussian.DysonOUForward
public import TauCeti.Probability.RandomMatrices.MatrixBrownian
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The actual matrix Brownian law in manuscript upper coordinates and its fresh diagonal increment. -/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace LevyProbe

private theorem realUpperEntries_add_cast {n : ℕ} (x : UpperEntries n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    realUpperEntries ((symmetricFill x).map Complex.ofReal + A) = x + realUpperEntries A := by
  funext q
  simp only [realUpperEntries, Matrix.add_apply, Complex.add_re, Matrix.map_apply,
    Complex.ofReal_re, symmetricFill, min_eq_left q.property, max_eq_right q.property, Pi.add_apply]

/-- The real upper coordinates of the actual matrix Brownian motion from a deterministic
start have the manuscript additive Gaussian law at every fixed time. -/
theorem hasLaw_realUpperEntries_matrixBrownian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsPreBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x : UpperEntries n) (t : ℝ≥0) :
    HasLaw (fun ω => realUpperEntries (TauCeti.Probability.matrixBrownian 1 n
      ((symmetricFill x).map Complex.ofReal) B t ω)) (gaussianFrom x (t : ℝ)) P := by
  let H₀ := (symmetricFill x).map Complex.ofReal
  let S (A : Matrix (Fin n) (Fin n) ℂ) := Real.sqrt (t : ℝ) • A
  let L (A : Matrix (Fin n) (Fin n) ℂ) := H₀ + A
  let ℓ (v : UpperEntries n) := x + v
  let r (w : UpperEntries n) := Real.sqrt (t : ℝ) • w
  let G := TauCeti.Probability.gaussianEnsembleLaw 1 n
  have hS : Measurable S := by unfold S; fun_prop
  have hL : Measurable L := by unfold L; fun_prop
  have hℓ : Measurable ℓ := by unfold ℓ; fun_prop
  have hr : Measurable r := by unfold r; fun_prop
  have hm := measurable_realUpperEntries n
  have hIn := TauCeti.Probability.hasLaw_matrixBrownian (β := 1) (H₀ := H₀) hB hInd t
  have hLaw : HasLaw (TauCeti.Probability.matrixBrownian 1 n H₀ B t) ((G.map S).map L) P := by
    unfold G
    rw [TauCeti.Probability.gaussianEnsembleLaw_def, Measure.map_map hS
      TauCeti.Probability.measurable_gaussianEnsemble,
      Measure.map_map hL (hS.comp TauCeti.Probability.measurable_gaussianEnsemble)]
    exact hIn
  have hMap : (((G.map S).map L).map realUpperEntries) = gaussianFrom x (t : ℝ) := by
    rw [Measure.map_map hm hL, show realUpperEntries ∘ L = ℓ ∘ realUpperEntries from
      funext (realUpperEntries_add_cast x), ← Measure.map_map hℓ hm,
      map_scaled_gaussianEnsembleLaw_one_realUpperEntries, Measure.map_map hℓ hr]
    rfl
  exact ((⟨hm.aemeasurable, hMap⟩ : HasLaw realUpperEntries (gaussianFrom x (t : ℝ)) ((G.map S).map L)).comp hLaw)

/-- The real upper increment of the actual matrix Brownian motion has variance time
`t-s` in the manuscript GOE normalization. -/
theorem hasLaw_realUpperEntries_matrixBrownian_sub {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsPreBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B t ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B s ω))
      ((goe n).map (fun w : UpperEntries n => Real.sqrt ↑(t-s : ℝ≥0) • w)) P := by
  let S (A : Matrix (Fin n) (Fin n) ℂ) := Real.sqrt ↑(t-s : ℝ≥0) • A
  let G := TauCeti.Probability.gaussianEnsembleLaw 1 n
  have hS : Measurable S := by unfold S; fun_prop
  have hIn := TauCeti.Probability.hasLaw_matrixBrownian_sub (β := 1) (H₀ := H₀) hB hInd hst
  have hLaw : HasLaw (fun ω => TauCeti.Probability.matrixBrownian 1 n H₀ B t ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B s ω) (G.map S) P := by
    unfold G
    rw [TauCeti.Probability.gaussianEnsembleLaw_def, Measure.map_map hS
      TauCeti.Probability.measurable_gaussianEnsemble]
    exact hIn
  have hMap := map_scaled_gaussianEnsembleLaw_one_realUpperEntries n ↑(t-s : ℝ≥0)
  exact ((⟨(measurable_realUpperEntries n).aemeasurable, hMap⟩ :
    HasLaw realUpperEntries _ (G.map S)).comp hLaw)

private theorem aemeasurable_brownianPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    AEMeasurable (fun ω t => B t ω) P := by
  classical
  let X (ω : Ω) : C(ℝ≥0, ℝ) := if h : Continuous (fun t => B t ω) then ⟨_, h⟩ else 0
  have hX : (fun ω => (X ω : ℝ≥0 → ℝ)) =ᵐ[P] (fun ω t => B t ω) := by
    filter_upwards [hB.cont] with ω hω
    simp only [X, dite_eq_left hω, ContinuousMap.coe_mk]
  have hEval (t : ℝ≥0) : AEMeasurable (fun ω => X ω t) P :=
    (hB.aemeasurable t).congr (hX.mono fun ω h => congrFun h t |>.symm)
  have hm : AEMeasurable X P := ContinuousMap.aemeasurable_iff_eval.2 hEval
  have hCo : Measurable (fun f : C(ℝ≥0, ℝ) => (f : ℝ≥0 → ℝ)) :=
    Measurable.of_eval (ContinuousMap.measurable_eval (Y := ℝ))
  exact (hCo.comp_aemeasurable hm).congr hX

/-- At two deterministic times, the complete rotated noise array in any measurable frame
of the past is a fresh GOE increment independent of the full past path. -/
theorem hasLaw_matrixBrownian_rotatedUpper {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0)
    {U : (Set.Iic t₀ → Matrix (Fin n) (Fin n) ℂ) → Matrix.orthogonalGroup (Fin n) ℝ} (hU : Measurable U) :
    let Past (ω : Ω) (t : Set.Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B t ω
    let Inc (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
    HasLaw (fun ω => (Past ω, orthogonalConjugation (U (Past ω)) (Inc ω)))
      ((P.map Past).prod ((goe n).map (fun w : UpperEntries n => Real.sqrt (s : ℝ) • w))) P := by
  intro Past Inc
  let X := Set.Iic t₀ → Matrix (Fin n) (Fin n) ℂ
  let V (g : ℝ≥0 → Matrix (Fin n) (Fin n) ℂ) := realUpperEntries (g s)
  let A (p : X × UpperEntries n) := (p.1, orthogonalConjugation (U p.1) p.2)
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  have hPre (ij : Fin n × Fin n) := (hB ij).toIsPreBrownianReal
  have hPast : AEMeasurable Past P := by
    have hInput : AEMeasurable (fun ω ij t => B ij t ω) P :=
      AEMeasurable.of_eval fun ij => aemeasurable_brownianPath (hB ij)
    have hPath : Measurable (fun f : (Fin n × Fin n → ℝ≥0 → ℝ) => fun t : Set.Iic t₀ =>
        H₀ + TauCeti.Probability.gaussianEnsemble 1 n (fun ij => f ij (t : ℝ≥0))) := by
      apply Measurable.of_eval
      intro t
      have hG : Measurable (fun f : (Fin n × Fin n → ℝ≥0 → ℝ) =>
          TauCeti.Probability.gaussianEnsemble 1 n (fun ij => f ij (t : ℝ≥0))) :=
        TauCeti.Probability.measurable_gaussianEnsemble.comp
          (Measurable.of_eval fun ij => (measurable_pi_apply (t : ℝ≥0)).comp (measurable_pi_apply ij))
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro j
      exact (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hG).const_add (H₀ i j)
    refine (hPath.comp_aemeasurable hInput).congr (ae_of_all _ fun ω => ?_)
    funext t
    exact (TauCeti.Probability.matrixBrownian_def (t : ℝ≥0) ω).symm
  have hInc : HasLaw Inc ((goe n).map (fun w : UpperEntries n => Real.sqrt (s : ℝ) • w)) P := by
    simpa [Inc] using hasLaw_realUpperEntries_matrixBrownian_sub hPre hInd H₀
      (show t₀ ≤ t₀+s from le_add_of_nonneg_right s.2)
  have hV : Measurable V := (measurable_realUpperEntries n).comp (measurable_pi_apply s)
  have hPair : IndepFun Past Inc P :=
    (TauCeti.Probability.indepFun_matrixBrownian_shift (β := 1) (H₀ := H₀) hPre hInd t₀).symm.comp
      (φ := id) (ψ := V) measurable_id hV
  have hA : Measurable A := measurable_fst.prodMk (measurable_stateConjugation hU)
  have hJoint := (indepFun_iff_map_prod_eq_prod_map_map hPast hInc.aemeasurable).mp hPair
  refine ⟨hA.comp_aemeasurable (hPast.prodMk hInc.aemeasurable), ?_⟩
  change P.map (A ∘ fun ω => (Past ω, Inc ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hA.aemeasurable (hPast.prodMk hInc.aemeasurable),
    hJoint, hInc.map_eq]
  exact map_prod_scaled_goe_stateConjugation (P.map Past) hU (s : ℝ)


/-- At any two deterministic times the projected diagonal noise in a measurable frame
of the past is a fresh Gaussian increment independent of the full past path. -/
theorem hasLaw_matrixBrownian_rotatedDiagonal {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t₀ s : ℝ≥0)
    {U : (Set.Iic t₀ → Matrix (Fin n) (Fin n) ℂ) → Matrix.orthogonalGroup (Fin n) ℝ} (hU : Measurable U) :
    let Past (ω : Ω) (t : Set.Iic t₀) := TauCeti.Probability.matrixBrownian 1 n H₀ B t ω
    let Inc (ω : Ω) := realUpperEntries (TauCeti.Probability.matrixBrownian 1 n H₀ B (t₀+s) ω -
      TauCeti.Probability.matrixBrownian 1 n H₀ B t₀ ω)
    HasLaw (fun ω => (Past ω, scaledGOEDiagonal 1 (orthogonalConjugation (U (Past ω)) (Inc ω))))
      ((P.map Past).prod (Measure.pi fun _ : Fin n => gaussianReal 0
        (⟨2*(s : ℝ) / (n : ℝ), by positivity⟩ : NNReal))) P := by
  intro Past Inc
  let F := Prod.map (id : (Set.Iic t₀ → Matrix (Fin n) (Fin n) ℂ) → _) (scaledGOEDiagonal (n := n) 1)
  let μ := (goe n).map (fun w : UpperEntries n => Real.sqrt (s : ℝ) • w)
  have hμ : IsProbabilityMeasure μ := by
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hF : Measurable F := measurable_id.prodMap (measurable_scaledGOEDiagonal n 1)
  have hPush : ((P.map Past).prod μ).map F = (P.map Past).prod
      (Measure.pi fun _ : Fin n => gaussianReal 0 (⟨2*(s : ℝ) / (n : ℝ), by positivity⟩ : NNReal)) := by
    unfold F
    rw [← Measure.map_prod_map (P.map Past) μ measurable_id (measurable_scaledGOEDiagonal n 1),
      Measure.map_id]
    congr 1
    exact map_scaled_goe_diagonal (n := n) (s := (s : ℝ)) s.2
  exact (⟨hF.aemeasurable, hPush⟩ : HasLaw F _ _).comp
    (hasLaw_matrixBrownian_rotatedUpper hB hInd H₀ t₀ s hU)


/-- From a deterministic real symmetric start, the spectra are simple at every point of
a prescribed countable collection of positive Brownian times almost surely. -/
theorem ae_matrixBrownian_strictSpectrum_on_countable_times {n : ℕ} {Ω ι : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsPreBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x : UpperEntries n)
    (t : ι → ℝ≥0) (ht : ∀ j, 0 < t j) :
    ∀ᵐ ω ∂P, ∀ j, StrictMono (ascendingGOEEigenvalue
      (realUpperEntries (TauCeti.Probability.matrixBrownian 1 n
        ((symmetricFill x).map Complex.ofReal) B (t j) ω))) := by
  refine ae_all_iff.2 fun j => ?_
  have h := hasLaw_realUpperEntries_matrixBrownian hB hInd x (t j)
  have hSimple := gaussianFrom_ae_strictMono_ascendingGOEEigenvalue x
    (show 0 < (t j : ℝ) from ht j)
  rw [← h.map_eq] at hSimple
  exact ae_of_ae_map h.aemeasurable hSimple

end LevyProbe
