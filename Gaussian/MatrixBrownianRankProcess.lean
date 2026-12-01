module

public import Gaussian.MatrixBrownianRankAdditivity
public import Gaussian.PreBrownianContinuousModification

/-! Brownian rank noise realized on the sample space of the actual matrix path. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

section RankProcess

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
  (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)
  {s : ℝ≥0} (hs : 0 < s)

/-- The mean-square rank process measured relative to the start of a positive-time window. -/
def matrixBrownianRankEndpointProcess (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  matrixBrownianRankEndpointL2 hB hInd x₀ hs t i ω

/-- The actual process increment over shifted times agrees with the direct mean-square
limit constructed on that interval. -/
theorem matrixBrownianRankEndpointProcess_sub_ae {u v : ℝ≥0} (huv : u ≤ v) (i : Fin n) :
    (fun ω => matrixBrownianRankEndpointProcess hB hInd x₀ hs v ω i -
        matrixBrownianRankEndpointProcess hB hInd x₀ hs u ω i) =ᵐ[P]
      (matrixBrownianRankEndpointL2 hB hInd x₀ (hs.trans_le (le_self_add (b:=u))) (v-u) i : Ω → ℝ) := by
  let A := matrixBrownianRankEndpointL2 hB hInd x₀ hs u i
  let C := matrixBrownianRankEndpointL2 hB hInd x₀ (hs.trans_le (le_self_add (b:=u))) (v-u) i
  have he := matrixBrownianRankEndpointL2_add hB hInd x₀ i hs u (v-u)
  rw [add_tsub_cancel_of_le huv] at he
  filter_upwards [Lp.coeFn_add A C] with ω hω
  change matrixBrownianRankEndpointL2 hB hInd x₀ hs v i ω - A ω = C ω
  rw [he]
  change (A+C) ω - A ω = C ω
  rw [show (A+C) ω = A ω + C ω from hω]
  ring

/-- `universalityperturbation2`: every finite family of successive rank-process increments
has the independent centered Gaussian law with per-rank variance `(2/n) * Δt`. -/
theorem hasLaw_matrixBrownianRankEndpointProcess_increments (t : ℕ → ℝ≥0) (ht : Monotone t) (m : ℕ) :
    HasLaw (fun ω (j : Fin m) i => matrixBrownianRankEndpointProcess hB hInd x₀ hs (t (j.val+1)) ω i -
      matrixBrownianRankEndpointProcess hB hInd x₀ hs (t j.val) ω i)
      (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0
        (2 * (t (j.val+1)-t j.val)/(n:ℝ≥0))) P := by
  let u (j : ℕ) := s+t j
  have hu : Monotone u := fun _ _ hj => add_le_add le_rfl (ht hj)
  have hu₀ : 0 < u 0 := hs.trans_le le_self_add
  have hLaw := hasLaw_matrixBrownianRankEndpointL2_blocks hB hInd x₀ u hu hu₀ m
  simp only [u, add_tsub_add_eq_tsub_left] at hLaw
  have hEq : ∀ᵐ ω ∂P, ∀ (j : Fin m) (i : Fin n),
      matrixBrownianRankEndpointProcess hB hInd x₀ hs (t (j.val+1)) ω i -
        matrixBrownianRankEndpointProcess hB hInd x₀ hs (t j.val) ω i =
      matrixBrownianRankEndpointL2 hB hInd x₀ (hs.trans_le (le_self_add (b:=t j.val)))
        (t (j.val+1)-t j.val) i ω :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i =>
      matrixBrownianRankEndpointProcess_sub_ae hB hInd x₀ hs (ht (Nat.le_succ j.val)) i
  exact hLaw.congr (hEq.mono fun ω hω => funext fun j => funext fun i => hω j i)

/-- The vector of mean-square rank endpoints has independent increments. -/
theorem hasIndepIncrements_matrixBrownianRankEndpointProcess :
    HasIndepIncrements (matrixBrownianRankEndpointProcess hB hInd x₀ hs) P := by
  intro m t ht
  let u (j : ℕ) := t ⟨min j m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hu : Monotone u := fun _ _ h => ht ((Fin.le_def).2 (min_le_min_right _ h))
  have h := (TauCeti.Probability.hasLaw_pi_iff.1
    (hasLaw_matrixBrownianRankEndpointProcess_increments hB hInd x₀ hs u hu m)).1
  convert h using 1
  ext j ω i
  have h₀ : u j.val = t j.castSucc := by
    unfold u
    congr 1
    exact Fin.eq_of_val_eq (min_eq_left j.isLt.le)
  have h₁ : u (j.val+1) = t j.succ := by
    unfold u
    congr 1
    exact Fin.eq_of_val_eq (min_eq_left (Nat.succ_le_of_lt j.isLt))
  simp only [Pi.sub_apply, h₀, h₁]

/-- `universalityperturbation2`: each normalized rank endpoint process is pre-Brownian.
The normalization makes each variance equal to the elapsed time. -/
theorem isPreBrownianReal_scaled_matrixBrownianRankEndpointProcess (i : Fin n) :
    IsPreBrownianReal (fun t ω => Real.sqrt ((n:ℝ)/2) *
      matrixBrownianRankEndpointProcess hB hInd x₀ hs t ω i) P := by
  let c := Real.sqrt ((n:ℝ)/2)
  have hn : (0:ℝ) < n := by exact_mod_cast ((Nat.zero_le i.val).trans_lt i.isLt)
  have hLaw (t : ℝ≥0) : HasLaw (fun ω => c * matrixBrownianRankEndpointProcess hB hInd x₀ hs t ω i)
      (gaussianReal 0 t) P := by
    let μ (_ : Fin n) := gaussianReal 0 (2*t/(n:ℝ≥0))
    have h := (measurePreserving_eval μ i).hasLaw.comp (hasLaw_matrixBrownianRankEndpointL2 hB hInd x₀ hs t)
    have hScale : HasLaw (fun x : ℝ => c*x) (gaussianReal 0 t) (μ i) := by
      refine ⟨(measurable_id.const_mul c).aemeasurable, ?_⟩
      unfold μ
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.eq
      change c^2 * (↑(2*t/(n:ℝ≥0) : ℝ≥0) : ℝ) = _
      push_cast
      rw [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)/2)]
      field_simp [hn.ne']
    exact hScale.comp h
  refine HasIndepIncrements.isPreBrownianReal_of_hasLaw hLaw ?_
  intro m t ht
  have hEval : Measurable (fun p : Fin n → ℝ => p i) := measurable_pi_apply i
  have hMeas : Measurable (fun p : Fin n → ℝ => c * p i) := hEval.const_mul c
  have h := (hasIndepIncrements_matrixBrownianRankEndpointProcess hB hInd x₀ hs m t ht).comp
    (fun (_ : Fin m) (p : Fin n → ℝ) => c * p i) (fun _ => hMeas)
  simpa only [Function.comp_def, Pi.sub_apply, mul_sub, c] using h

/-- `universalityperturbation2`: the normalized mean-square rank endpoints admit a family of
continuous Brownian versions on the same probability space as the original matrix process. -/
theorem exists_matrixBrownianRankContinuousDriver :
    ∃ W : Fin n → ℝ≥0 → Ω → ℝ, (∀ i, IsBrownianReal (W i) P) ∧
      (∀ t i, (fun ω => Real.sqrt ((n:ℝ)/2) *
        matrixBrownianRankEndpointProcess hB hInd x₀ hs t ω i) =ᵐ[P] W i t) := by
  choose W hW hEq using fun i => exists_isBrownianReal_modification
    (isPreBrownianReal_scaled_matrixBrownianRankEndpointProcess hB hInd x₀ hs i) (hB (i,i))
  exact ⟨W, hW, fun t i => hEq i t⟩

end RankProcess

end LevyProbe
