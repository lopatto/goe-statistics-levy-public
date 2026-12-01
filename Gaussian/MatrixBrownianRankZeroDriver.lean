module

public import Gaussian.MatrixBrownianRankZeroTimeLaw
public import Gaussian.PreBrownianContinuousModification

/-! Continuous time-zero rank drivers with the standard joint Brownian increment laws. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyProbe

/-- Applying the standard Dyson noise normalization to each rank makes its Gaussian variance
exactly the time-step length, while preserving the block and rank product law. -/
theorem hasLaw_standardizeDysonGaussianBlocks {n : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) :
    HasLaw (fun z : ι → Fin n → ℝ => fun a i => Real.sqrt ((n:ℝ)/2)*z a i)
      (Measure.pi fun a : ι => Measure.pi fun _ : Fin n => gaussianReal 0 (v a))
      (Measure.pi fun a : ι => Measure.pi fun _ : Fin n => gaussianReal 0 (2*v a/(n:ℝ≥0))) := by
  let c := Real.sqrt ((n:ℝ)/2)
  let μ (a : ι) (_ : Fin n) := gaussianReal 0 (2*v a/(n:ℝ≥0))
  let ν (a : ι) (_ : Fin n) := gaussianReal 0 (v a)
  have hm : Measurable (fun x : ℝ => c*x) := measurable_id.const_mul c
  have hScale (a : ι) (i : Fin n) : HasLaw (fun x : ℝ => c*x) (ν a i) (μ a i) := by
    refine ⟨hm.aemeasurable, ?_⟩
    have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    unfold μ ν
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    change c^2 * (↑(2*v a/(n:ℝ≥0) : ℝ≥0) : ℝ) = _
    push_cast
    rw [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)/2)]
    field_simp [hn.ne']
  let row (z : Fin n → ℝ) (i : Fin n) := c*z i
  have hRowM : Measurable row := Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)
  have hRow (a : ι) : HasLaw row (Measure.pi (ν a)) (Measure.pi (μ a)) :=
    (iIndepFun_pi (μ:=μ a) (fun _ => hm.aemeasurable)).hasLaw_pi fun i =>
      (hScale a i).comp (measurePreserving_eval (μ a) i).hasLaw
  exact (iIndepFun_pi (μ:=fun a => Measure.pi (μ a)) (fun _ => hRowM.aemeasurable)).hasLaw_pi
    fun a => (hRow a).comp (measurePreserving_eval (fun b => Measure.pi (μ b)) a).hasLaw

section ZeroDriver

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
  (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)

/-- The time-zero rank process at standard Brownian normalization. -/
def matrixBrownianRankStandardZeroProcess (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  Real.sqrt ((n:ℝ)/2) * matrixBrownianRankZeroProcess hB hInd x₀ t ω i

/-- These normalized rank increments have the product law of standard Brownian increments. -/
theorem hasLaw_matrixBrownianRankStandardZeroProcess_increments (t : ℕ → ℝ≥0)
    (ht : Monotone t) (m : ℕ) :
    HasLaw (fun ω (j : Fin m) i => matrixBrownianRankStandardZeroProcess hB hInd x₀ (t (j.val+1)) ω i -
      matrixBrownianRankStandardZeroProcess hB hInd x₀ (t j.val) ω i)
      (Measure.pi fun j : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 (t (j.val+1)-t j.val)) P := by
  have h := (hasLaw_standardizeDysonGaussianBlocks (n:=n) (fun j : Fin m => t (j.val+1)-t j.val)).comp
    (hasLaw_matrixBrownianRankZeroProcess_increments hB hInd x₀ t ht m)
  refine h.congr (ae_of_all _ fun ω => funext fun j => funext fun i => ?_)
  simp only [matrixBrownianRankStandardZeroProcess, Function.comp_apply, mul_sub]

/-- The time-zero standard rank process vanishes at its initial time almost surely. -/
theorem ae_matrixBrownianRankStandardZeroProcess_zero :
    ∀ᵐ ω ∂P, ∀ i, matrixBrownianRankStandardZeroProcess hB hInd x₀ 0 ω i = 0 := by
  have hAE := Lp.coeFn_zero ℝ 2 P
  filter_upwards [hAE] with ω hω
  intro i
  unfold matrixBrownianRankStandardZeroProcess matrixBrownianRankZeroProcess
  rw [matrixBrownianRankZeroEndpointL2_zero]
  change Real.sqrt ((n:ℝ)/2) * ((0 : Lp ℝ 2 P) ω) = 0
  rw [show ((0 : Lp ℝ 2 P) ω) = 0 from hω, mul_zero]

/-- Each single time of the normalized rank process has the centered Brownian product law. -/
theorem hasLaw_matrixBrownianRankStandardZeroProcess_eval (T : ℝ≥0) :
    HasLaw (matrixBrownianRankStandardZeroProcess hB hInd x₀ T)
      (Measure.pi fun _ : Fin n => gaussianReal 0 T) P := by
  let t (j : ℕ) := if j = 0 then 0 else T
  have ht : Monotone t := by
    apply monotone_nat_of_le_succ
    intro j
    cases j <;> simp [t]
  let μ (_ : Fin 1) := Measure.pi fun _ : Fin n => gaussianReal 0 T
  have h := hasLaw_matrixBrownianRankStandardZeroProcess_increments hB hInd x₀ t ht 1
  have hV (j : Fin 1) : t (j.val+1)-t j.val = T := by
    have he : j = 0 := Subsingleton.elim _ _
    simp [t,he]
  simp only [hV] at h
  apply ((measurePreserving_eval μ 0).hasLaw.comp h).congr
  filter_upwards [ae_matrixBrownianRankStandardZeroProcess_zero hB hInd x₀] with ω hω
  funext i
  simp only [Function.comp_apply, Function.eval, t, Fin.val_zero, Nat.zero_add,
    Nat.one_ne_zero, ite_false, ite_eq_left, hω, sub_zero]

/-- The normalized time-zero process has independent vector increments. -/
theorem hasIndepIncrements_matrixBrownianRankStandardZeroProcess :
    HasIndepIncrements (matrixBrownianRankStandardZeroProcess hB hInd x₀) P := by
  intro m t ht
  let u (j : ℕ) := t ⟨min j m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hu : Monotone u := fun _ _ h => ht ((Fin.le_def).2 (min_le_min_right _ h))
  have h := (TauCeti.Probability.hasLaw_pi_iff.1
    (hasLaw_matrixBrownianRankStandardZeroProcess_increments hB hInd x₀ u hu m)).1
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

/-- A continuous version of the normalized time-zero process consists of standard Brownian
rank coordinates and retains every finite joint increment law. -/
theorem exists_matrixBrownianRankContinuousZeroDriver :
    ∃ W : ℝ≥0 → Ω → Fin n → ℝ, (∀ i, IsBrownianReal (fun t ω => W t ω i) P) ∧
      (∀ t, matrixBrownianRankStandardZeroProcess hB hInd x₀ t =ᵐ[P] W t) ∧
      ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ m,
        HasLaw (fun ω (a : Fin m) i => W (t (a.val+1)) ω i - W (t a.val) ω i)
          (Measure.pi fun a : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 (t (a.val+1)-t a.val)) P := by
  let X := matrixBrownianRankStandardZeroProcess hB hInd x₀
  have hI := hasIndepIncrements_matrixBrownianRankStandardZeroProcess hB hInd x₀
  have hPre (i : Fin n) : IsPreBrownianReal (fun t ω => X t ω i) P := by
    apply HasIndepIncrements.isPreBrownianReal_of_hasLaw
    · intro T
      exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 T) i).hasLaw.comp
        (hasLaw_matrixBrownianRankStandardZeroProcess_eval hB hInd x₀ T)
    · exact hI.map (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i)
  choose W hW hMod using fun i => exists_isBrownianReal_modification (hPre i) (hB (i,i))
  let Y (t : ℝ≥0) (ω : Ω) (i : Fin n) := W i t ω
  have hY (t : ℝ≥0) : X t =ᵐ[P] Y t := by
    filter_upwards [ae_all_iff.2 (fun i => hMod i t)] with ω hω
    exact funext hω
  refine ⟨Y, hW, hY, ?_⟩
  intro t ht m
  apply (hasLaw_matrixBrownianRankStandardZeroProcess_increments hB hInd x₀ t ht m).congr
  have hAE : ∀ᵐ ω ∂P, ∀ a : Fin m,
      X (t (a.val+1)) ω = Y (t (a.val+1)) ω ∧ X (t a.val) ω = Y (t a.val) ω :=
    ae_all_iff.2 fun a => (hY (t (a.val+1))).and (hY (t a.val))
  filter_upwards [hAE] with ω hω
  funext a i
  change Y (t (a.val+1)) ω i - Y (t a.val) ω i = X (t (a.val+1)) ω i-X (t a.val) ω i
  rw [(hω a).1, (hω a).2]

end ZeroDriver

end LevyProbe
