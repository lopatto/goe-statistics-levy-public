module

public import Gaussian.MatrixBrownianRankIntervalLaw
public import Gaussian.MatrixBrownianPastLimitLaw
import TauCeti.MeasureTheory.Constructions.Pi

/-! Independence of future rank endpoints from the full matrix history at their initial time. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators Topology

namespace LevyProbe

/-- The full preceding matrix history is independent of the entire rank-observation grid. -/
theorem indepFun_matrixBrownianPast_rankIncrement_grid_prefix {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) :
    IndepFun (fun ω (u : Iic (t 0)) => TauCeti.Probability.matrixBrownian 1 n H₀ B u ω)
      (fun ω (j : Fin m) => matrixBrownianRankIncrement B H₀ (t j.val) (t (j.val+1)) ω) P := by
  let U (j : ℕ) (p : MatrixBrownianPast n (t j)) := (ascendingGOEFrame n (matrixBrownianPastUpper p))⁻¹
  have hU (j : ℕ) : Measurable (U j) :=
    ((measurable_ascendingGOEFrame n).comp measurable_matrixBrownianPastUpper).inv
  have hEq : (fun ω (j : Fin m) => matrixBrownianRankIncrement B H₀ (t j.val) (t (j.val+1)) ω) =
      (fun ω (j : Fin m) => matrixBrownianRotatedDiagonal B H₀ (t j.val) (t (j.val+1)) (U j.val) ω) := by
    funext ω j i
    exact matrixBrownianRankIncrement_eq_rotatedDiagonal B H₀ (ht (Nat.le_succ j.val)) ω i
  rw [hEq]
  exact indepFun_matrixBrownianPast_rotatedDiagonal_grid_prefix hB hInd H₀ t ht U hU m

/-- `universalityperturbation2`: the finite block rank sums have their exact Gaussian product
law independently of the full history at the initial time of the first block. -/
theorem hasLaw_matrixBrownianPast_rankDyadicBlockSums {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P) (hInd : iIndepFun (fun ij ω t => B ij t ω) P)
    (H₀ : Matrix (Fin n) (Fin n) ℂ) (t : ℕ → ℝ≥0) (ht : Monotone t) (m k : ℕ) :
    let past (ω : Ω) (v : Iic (t 0)) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
    HasLaw (fun ω => (past ω, fun a : Fin m => matrixBrownianRankDyadicSum B H₀ (t a.val)
      (t (a.val+1) - t a.val) k ω))
      ((P.map past).prod (Measure.pi fun a : Fin m => Measure.pi fun _ : Fin n =>
        gaussianReal 0 (2 * (t (a.val+1) - t a.val) / (n:ℝ≥0)))) P := by
  intro past
  let _ : IsProbabilityMeasure P := hInd.isProbabilityMeasure
  let q : ℕ := 2^k
  let u := matrixBrownianRankBlockTime t k
  let r := matrixBrownianRestrictPast (n:=n) (s:=t 0) (t:=u 0) (by
    simp [u, matrixBrownianRankBlockTime, matrixBrownianShiftedDyadicTime])
  have hr : Measurable r := measurable_matrixBrownianRestrictPast _
  let e : Fin m × Fin q ≃ Fin (m*q) := finProdFinEquiv
  let F (z : Fin (m*q) → Fin n → ℝ) (a : Fin m) (i : Fin n) := ∑ b : Fin q, z (e (a,b)) i
  have hF : Measurable F := Measurable.of_eval fun a => Measurable.of_eval fun i =>
    Finset.measurable_sum _ fun b _ => (measurable_pi_apply i).comp (measurable_pi_apply (e (a,b)))
  let Z (ω : Ω) (j : Fin (m*q)) := matrixBrownianRankIncrement B H₀ (u j.val) (u (j.val+1)) ω
  let Y (ω : Ω) (a : Fin m) := matrixBrownianRankDyadicSum B H₀ (t a.val) (t (a.val+1)-t a.val) k ω
  have hStart (a : Fin m) (b : Fin q) : u (e (a,b)).val =
      matrixBrownianShiftedDyadicTime (t a.val) (t (a.val+1)-t a.val) k b.val :=
    matrixBrownianRankBlockTime_apply t ht k a.val b.val b.isLt.le
  have hEnd (a : Fin m) (b : Fin q) : u ((e (a,b)).val+1) =
      matrixBrownianShiftedDyadicTime (t a.val) (t (a.val+1)-t a.val) k (b.val+1) := by
    have h : (e (a,b)).val+1 = (b.val+1)+2^k*a.val := by change b.val+2^k*a.val+1 = _; ac_rfl
    exact (congrArg u h).trans
      (matrixBrownianRankBlockTime_apply t ht k a.val (b.val+1) (Nat.succ_le_of_lt b.isLt))
  have hFEq : F ∘ Z = Y := by
    funext ω a i
    let w := matrixBrownianShiftedDyadicTime (t a.val) (t (a.val+1)-t a.val) k
    change (∑ b : Fin q, matrixBrownianRankIncrement B H₀ (u (e (a,b)).val) (u ((e (a,b)).val+1)) ω i) =
      matrixBrownianRankDyadicSum B H₀ (t a.val) (t (a.val+1)-t a.val) k ω i
    simp_rw [hStart, hEnd]
    exact Fin.sum_univ_eq_sum_range
      (fun b : ℕ => matrixBrownianRankIncrement B H₀ (w b) (w (b+1)) ω i) q
  have hI := (indepFun_matrixBrownianPast_rankIncrement_grid_prefix hB hInd H₀ u
    (monotone_matrixBrownianRankBlockTime t ht k) (m*q)).comp hr hF
  change IndepFun past (F ∘ Z) P at hI
  rw [hFEq] at hI
  have hPast : AEMeasurable past P := measurable_fst.comp_aemeasurable
    (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ (t 0) 0).aemeasurable
  exact hI.hasLaw_prod (hasLaw_map hPast) (hasLaw_matrixBrownianRankDyadicBlockSums hB hInd H₀ t ht m k)

/-- `universalityperturbation2`: the adjacent mean-square endpoints retain their product
Gaussian law jointly with, and independently of, the original initial matrix history. -/
theorem hasLaw_matrixBrownianPast_rankEndpointL2_blocks {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ht₀ : 0 < t 0) (m : ℕ) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let past (ω : Ω) (v : Iic (t 0)) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
    let hpos (a : Fin m) := ht₀.trans_le (ht (Nat.zero_le a.val))
    HasLaw (fun ω => (past ω, fun (a : Fin m) i =>
      matrixBrownianRankEndpointL2 hB hInd x₀ (hpos a) (t (a.val+1)-t a.val) i ω))
      ((P.map past).prod (Measure.pi fun a : Fin m => Measure.pi fun _ : Fin n =>
        gaussianReal 0 (2 * (t (a.val+1) - t a.val) / (n : ℝ≥0)))) P := by
  intro H₀ past hpos
  let I := Fin m × Fin n
  let T (a : Fin m) := t (a.val+1) - t a.val
  let μ (a : Fin m) (_ : Fin n) := gaussianReal 0 (2 * T a / (n : ℝ≥0))
  let ν := Measure.pi fun ai : I => μ ai.1 ai.2
  let ν' := Measure.pi fun a : Fin m => Measure.pi (μ a)
  let F (k : ℕ) (ω : Ω) (ai : I) := matrixBrownianRankDyadicSum B H₀ (t ai.1.val) (T ai.1) k ω ai.2
  let Y (ai : I) := matrixBrownianRankEndpointL2 hB hInd x₀ (hpos ai.1) (T ai.1) ai.2
  let e := TauCeti.measurePreserving_curry μ
  have hPast : AEMeasurable past P := measurable_fst.comp_aemeasurable
    (hasLaw_matrixBrownian_past_and_realUpperIncrement hB hInd H₀ (t 0) 0).aemeasurable
  let _ : IsProbabilityMeasure (P.map past) := (Measure.isProbabilityMeasure_map_iff hPast).2 inferInstance
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun ai : I => μ ai.1 ai.2))
  let _ : IsProbabilityMeasure ν' := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun a : Fin m => Measure.pi (μ a)))
  have hCurried (k : ℕ) : HasLaw (fun ω => (past ω, fun (a : Fin m) i => F k ω (a,i)))
      ((P.map past).prod ν') P := hasLaw_matrixBrownianPast_rankDyadicBlockSums hB hInd H₀ t ht m k
  have hFlat (k : ℕ) : HasLaw (fun ω => (past ω, F k ω)) ((P.map past).prod ν) P :=
    ((MeasurePreserving.id (P.map past)).prod e.symm).hasLaw.comp (hCurried k)
  have hY : AEMeasurable (fun ω ai => Y ai ω) P := aemeasurable_pi_iff.2
    fun ai => (Lp.aestronglyMeasurable (Y ai)).aemeasurable
  have hT (ai : I) : TendstoInMeasure P (fun k ω => F k ω ai) atTop (Y ai : Ω → ℝ) :=
    (tendstoInMeasure_of_tendsto_Lp
      (tendsto_matrixBrownianRankDyadicSum_endpointL2 hB hInd x₀ (hpos ai.1) (T ai.1) ai.2)).congr_left
      (fun k => (memLp_matrixBrownianRankDyadicSum hB hInd x₀ (hpos ai.1) (T ai.1) k ai.2).coeFn_toLp)
  have hLimit := hasLaw_prod_of_tendstoInMeasure_right hPast hY (tendstoInMeasure_finite_real_pi hT) hFlat
  exact ((MeasurePreserving.id (P.map past)).prod e).hasLaw.comp hLimit

end LevyProbe
