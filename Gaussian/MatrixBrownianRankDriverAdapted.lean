module

public import Gaussian.DysonSolutionPrefix
public import Gaussian.MatrixBrownianShiftedDriverWindow
public import Gaussian.MatrixBrownianGridIsometry
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! The cumulative rank signal is a measurable functional of the previously observed matrix. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Rigidity Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace LevyProbe

/-- Every shifted Dyson grid sum depends measurably on the matrix history through its terminal
time, even when the history is recorded through a later time. -/
theorem exists_matrixBrownianRankDyadicSum_pastFactor {n : ℕ} {s t r : ℝ≥0} (htr : t ≤ r)
    (k : ℕ) (i : Fin n) :
    ∃ F : MatrixBrownianPast n (s+r) → ℝ, Measurable F ∧
      ∀ {Ω : Type*} (B : Fin n × Fin n → ℝ≥0 → Ω → ℝ) (H₀ : Matrix (Fin n) (Fin n) ℂ) (ω : Ω),
        matrixBrownianRankDyadicSum B H₀ s t k ω i =
          F (fun v : Iic (s+r) => TauCeti.Probability.matrixBrownian 1 n H₀ B v ω) := by
  let q : ℕ := 2^k
  let u := matrixBrownianShiftedDyadicTime s t k
  have hm : Monotone u := monotone_matrixBrownianShiftedDyadicTime s t k
  have hEnd (j : Fin q) : u j.val + (u (j.val+1)-u j.val) ≤ s+r := by
    rw [add_tsub_cancel_of_le (hm (Nat.le_succ j.val))]
    have h := hm (Nat.succ_le_of_lt j.isLt)
    have he : u q = s+t := by
      unfold u matrixBrownianShiftedDyadicTime
      rw [matrixBrownianDyadicTime_last]
    exact (h.trans_eq he).trans (add_le_add_right htr s)
  let A (j : Fin q) (p : MatrixBrownianPast n (s+r)) :=
    let e := matrixBrownianSegmentFromPast (hEnd j) p
    inner ℝ (matrixBrownianRankTestAt le_rfl i e.1) (Herm.ofPair e.2)
  have hA (j : Fin q) : Measurable (A j) := by
    let hseg := measurable_matrixBrownianSegmentFromPast (n:=n) (hEnd j)
    exact ((measurable_matrixBrownianRankTestAt le_rfl i).comp hseg.fst).inner
      ((Herm.measurable_ofPair n).comp hseg.snd)
  refine ⟨fun p => ∑ j : Fin q, A j p, Finset.measurable_sum _ fun j _ => hA j,?_⟩
  intro Ω B H₀ ω
  change (∑ j ∈ Finset.range q, matrixBrownianLinearIncrement B H₀ (u j) (u (j+1)-u j)
      (matrixBrownianRankTestAt le_rfl i) ω) = _
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

/-- The canonical mean-square limit is a measurable functional of the terminal matrix history.
A subsequential pointwise limit can be taken on the history space itself. -/
theorem exists_matrixBrownianRankEndpointProcess_pastFactor {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n) {s : ℝ≥0} (hs : 0 < s)
    {t r : ℝ≥0} (htr : t ≤ r) (i : Fin n) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let Past (ω : Ω) (v : Iic (s+r)) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
    ∃ F : MatrixBrownianPast n (s+r) → ℝ, Measurable F ∧
      (fun ω => matrixBrownianRankEndpointProcess hB hInd x₀ hs t ω i) =ᵐ[P] F ∘ Past := by
  intro H₀ Past
  choose F hF hEq using fun k => exists_matrixBrownianRankDyadicSum_pastFactor (n:=n) (s:=s) htr k i
  let X := matrixBrownianRankEndpointL2 hB hInd x₀ hs t i
  have hL : TendstoInMeasure P (fun k ω => matrixBrownianRankDyadicSum B H₀ s t k ω i)
      atTop (X : Ω → ℝ) :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_matrixBrownianRankDyadicSum_endpointL2 hB hInd x₀ hs t i)).congr_left
      (fun k => (memLp_matrixBrownianRankDyadicSum hB hInd x₀ hs t k i).coeFn_toLp)
  obtain ⟨u,_,hu⟩ := hL.exists_seq_tendsto_ae
  let G (p : MatrixBrownianPast n (s+r)) := limUnder atTop (fun k => F (u k) p)
  have hG : Measurable G := (StronglyMeasurable.limUnder (fun k => (hF (u k)).stronglyMeasurable)).measurable
  refine ⟨G,hG,?_⟩
  filter_upwards [hu] with ω hω
  change X ω = limUnder atTop (fun k => F (u k) (Past ω))
  have hSeq : (fun k => F (u k) (Past ω)) = (fun k => matrixBrownianRankDyadicSum B H₀ s t (u k) ω i) :=
    funext fun k => (hEq (u k) B H₀ ω).symm
  rw [hSeq,hω.limUnder_eq]

/-- The whole compact prefix of the continuous rank signal is a measurable functional of the
original matrix history at the terminal time of that prefix. -/
theorem exists_matrixBrownianRankContinuousDriver_prefix_pastFactor {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n) {s : ℝ≥0} (hs : 0 < s)
    {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hMod : ∀ t i, (fun ω => Real.sqrt ((n:ℝ)/2) *
      matrixBrownianRankEndpointProcess hB hInd x₀ hs t ω i) =ᵐ[P] W i t)
    {a : ℝ} {r T : ℝ≥0} (hrT : r ≤ T) {C : Ω → DysonWindowPath n T}
    (hCW : ∀ᵐ ω ∂P, ∀ t : Icc (0:ℝ) (T:ℝ), C ω t = a • (fun i => W i t.val.toNNReal ω)) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let Past (ω : Ω) (v : Iic (s+r)) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
    ∃ F : MatrixBrownianPast n (s+r) → DysonWindowPath n r, Measurable F ∧
      (fun ω => restrictDysonWindowPath (show (r:ℝ) ≤ T by exact_mod_cast hrT) (C ω)) =ᵐ[P] F ∘ Past := by
  intro H₀ Past
  let J := Icc (0:ℝ) (r:ℝ)
  let h : (r:ℝ) ≤ T := by exact_mod_cast hrT
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense J
  let _ : Countable D := hDc
  let enc (Y : DysonWindowPath n r) (d : D) := Y d.val
  have hEnc : Continuous enc := continuous_pi fun d => continuous_eval_const d.val
  have hInj : Function.Injective enc := by
    intro Y Z hEq
    exact ContinuousMap.ext (congr_fun (Continuous.ext_on hDd Y.continuous Z.continuous
      fun t ht => congr_fun hEq (⟨t,ht⟩ : D)))
  obtain ⟨dec,hDec,hLeft⟩ := (hEnc.measurableEmbedding hInj).exists_measurable_extend
    (measurable_id : Measurable (id : DysonWindowPath n r → DysonWindowPath n r)) (fun _ => ⟨0⟩)
  have hTime (d : D) : d.val.val.toNNReal ≤ r := by
    exact_mod_cast (show (d.val.val.toNNReal : ℝ) ≤ (r:ℝ) by
      rw [Real.coe_toNNReal _ d.val.property.1]
      exact d.val.property.2)
  choose G hG hGEq using fun (d : D) (i : Fin n) =>
    exists_matrixBrownianRankEndpointProcess_pastFactor hB hInd x₀ hs (hTime d) i
  let H (p : MatrixBrownianPast n (s+r)) (d : D) (i : Fin n) :=
    a * (Real.sqrt ((n:ℝ)/2) * G d i p)
  have hH : Measurable H := Measurable.of_eval fun d => Measurable.of_eval fun i =>
    ((hG d i).const_mul _).const_mul a
  refine ⟨dec ∘ H,hDec.comp hH,?_⟩
  have hR : ∀ᵐ ω ∂P, ∀ (d : D) (i : Fin n), G d i (Past ω) =
      matrixBrownianRankEndpointProcess hB hInd x₀ hs d.val.val.toNNReal ω i :=
    ae_all_iff.2 fun d => ae_all_iff.2 fun i => (hGEq d i).symm
  have hM : ∀ᵐ ω ∂P, ∀ (d : D) (i : Fin n), Real.sqrt ((n:ℝ)/2) *
      matrixBrownianRankEndpointProcess hB hInd x₀ hs d.val.val.toNNReal ω i =
      W i d.val.val.toNNReal ω := ae_all_iff.2 fun d => ae_all_iff.2 fun i => hMod d.val.val.toNNReal i
  filter_upwards [hCW,hR,hM] with ω hω hRω hMω
  let Z := restrictDysonWindowPath h (C ω)
  have hEq : enc Z = H (Past ω) := by
    funext d i
    let v : Icc (0:ℝ) (T:ℝ) := ⟨d.val.val,d.val.property.1,d.val.property.2.trans h⟩
    change C ω v i = _
    rw [hω v]
    change a * W i d.val.val.toNNReal ω = a * (Real.sqrt ((n:ℝ)/2) * G d i (Past ω))
    rw [hRω d i,hMω d i]
  change Z = dec (H (Past ω))
  rw [← hEq]
  exact (congr_fun hLeft Z).symm

end LevyProbe
