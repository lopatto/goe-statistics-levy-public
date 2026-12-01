module

public import Gaussian.MatrixBrownianRankProcess
public import Gaussian.MatrixBrownianRankPastLaw

/-! The future increments of the continuous Dyson rank noise and the original matrix history. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

section Future

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
  (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n) {s : ℝ≥0} (hs : 0 < s)

/-- `universalityperturbation2`: the rank-process increments on a positive-time partition
have jointly Gaussian law independently of the original history up to its initial time. -/
theorem hasLaw_matrixBrownianPast_rankEndpointProcess_increments (t : ℕ → ℝ≥0) (ht : Monotone t)
    (m : ℕ) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let past (ω : Ω) (v : Iic (s+t 0)) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
    HasLaw (fun ω => (past ω, fun (j : Fin m) i =>
      matrixBrownianRankEndpointProcess hB hInd x₀ hs (t (j.val+1)) ω i -
        matrixBrownianRankEndpointProcess hB hInd x₀ hs (t j.val) ω i))
      ((P.map past).prod (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n =>
        gaussianReal 0 (2 * (t (j.val+1)-t j.val)/(n:ℝ≥0)))) P := by
  intro H₀ past
  let u (j : ℕ) := s+t j
  have hu : Monotone u := fun _ _ hj => add_le_add le_rfl (ht hj)
  have hu₀ : 0 < u 0 := hs.trans_le le_self_add
  have hL := hasLaw_matrixBrownianPast_rankEndpointL2_blocks hB hInd x₀ u hu hu₀ m
  simp only [u, add_tsub_add_eq_tsub_left] at hL
  have hEq : ∀ᵐ ω ∂P, ∀ (j : Fin m) (i : Fin n),
      matrixBrownianRankEndpointProcess hB hInd x₀ hs (t (j.val+1)) ω i -
        matrixBrownianRankEndpointProcess hB hInd x₀ hs (t j.val) ω i =
      matrixBrownianRankEndpointL2 hB hInd x₀ (hs.trans_le (le_self_add (b:=t j.val)))
        (t (j.val+1)-t j.val) i ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i =>
      matrixBrownianRankEndpointProcess_sub_ae hB hInd x₀ hs (ht (Nat.le_succ j.val)) i
  exact hL.congr (hEq.mono fun ω hω => Prod.ext rfl (funext fun j => funext fun i => hω j i))

/-- Future increments of every continuous version from the rank construction are independent
of the full original matrix history through the start of the increment grid. -/
theorem indepFun_matrixBrownianPast_rankContinuousDriver_increments
    {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hMod : ∀ t i, (fun ω => Real.sqrt ((n:ℝ)/2) *
      matrixBrownianRankEndpointProcess hB hInd x₀ hs t ω i) =ᵐ[P] W i t)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) :
    let H₀ := (symmetricFill x₀).map Complex.ofReal
    let past (ω : Ω) (v : Iic (s+t 0)) := TauCeti.Probability.matrixBrownian 1 n H₀ B v ω
    IndepFun past (fun ω (j : Fin m) i => W i (t (j.val+1)) ω - W i (t j.val) ω) P := by
  intro H₀ past
  let c := Real.sqrt ((n:ℝ)/2)
  let R (ω : Ω) (j : Fin m) (i : Fin n) :=
    matrixBrownianRankEndpointProcess hB hInd x₀ hs (t (j.val+1)) ω i -
      matrixBrownianRankEndpointProcess hB hInd x₀ hs (t j.val) ω i
  have hLaw := hasLaw_matrixBrownianRankEndpointProcess_increments hB hInd x₀ hs t ht m
  have hJoint := hasLaw_matrixBrownianPast_rankEndpointProcess_increments hB hInd x₀ hs t ht m
  have hPast : AEMeasurable past P := measurable_fst.comp_aemeasurable hJoint.aemeasurable
  have hI : IndepFun past R P := (indepFun_iff_map_prod_eq_prod_map_map hPast hLaw.aemeasurable).2
    (by rw [hLaw.map_eq]; exact hJoint.map_eq)
  let F (r : Fin m → Fin n → ℝ) (j : Fin m) (i : Fin n) := c*r j i
  have hEval (j : Fin m) (i : Fin n) : Measurable (fun r : Fin m → Fin n → ℝ => r j i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hF : Measurable F := Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (hEval j i).const_mul c
  refine (hI.comp (φ:=id) measurable_id hF).congr .rfl ?_
  have hAe : ∀ᵐ ω ∂P, ∀ (j : Fin m) (i : Fin n),
      c * matrixBrownianRankEndpointProcess hB hInd x₀ hs (t j.val) ω i = W i (t j.val) ω ∧
      c * matrixBrownianRankEndpointProcess hB hInd x₀ hs (t (j.val+1)) ω i = W i (t (j.val+1)) ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => (hMod (t j.val) i).and (hMod (t (j.val+1)) i)
  filter_upwards [hAe] with ω hω
  funext j i
  simp only [Function.comp_apply, F, R, mul_sub, (hω j i).1, (hω j i).2]

end Future

end LevyProbe
