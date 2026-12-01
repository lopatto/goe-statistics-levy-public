module

public import Gaussian.MatrixBrownianRankAdditivity
public import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.Probability.Distributions.Gaussian.Moments

/-! The coherent `L²` rank endpoints extend continuously to time zero. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace LevyProbe

section ZeroTime

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ} (hB : ∀ ij, IsBrownianReal (B ij) P)
  (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (x₀ : UpperEntries n)

/-- The exact `L²` norm of one actual rank endpoint is the square root of its elapsed Gaussian
variance. -/
theorem norm_matrixBrownianRankEndpointL2 {s : ℝ≥0} (hs : 0 < s) (T : ℝ≥0) (i : Fin n) :
    ‖matrixBrownianRankEndpointL2 hB hInd x₀ hs T i‖ = Real.sqrt (2*(T:ℝ)/(n:ℝ)) := by
  let X := matrixBrownianRankEndpointL2 hB hInd x₀ hs T i
  let v := 2*T/(n:ℝ≥0)
  let μ (_ : Fin n) := gaussianReal 0 v
  have hX : HasLaw (X : Ω→ℝ) (gaussianReal 0 v) P :=
    (measurePreserving_eval μ i).hasLaw.comp (hasLaw_matrixBrownianRankEndpointL2 hB hInd x₀ hs T)
  have hi : (∫ ω, (X ω)^2 ∂P) = (v:ℝ) := by
    have hp : AEStronglyMeasurable (fun x : ℝ => x^2) (gaussianReal 0 v) :=
      (continuous_id.pow 2).aestronglyMeasurable
    calc
      _ = ∫ x, x^2 ∂gaussianReal 0 v := hX.integral_comp hp
      _ = _ := by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using
        TauCeti.Probability.integral_sq_gaussianReal 0 v
  have hSq : ‖X‖^2 = (v:ℝ) := by
    rw [← hi, ← norm_toLp_two_sq_eq_integral (Lp.memLp X), Lp.toLp_coeFn]
  have hN := congrArg Real.sqrt hSq
  simpa only [Real.sqrt_sq (norm_nonneg _), v, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_natCast] using hN

/-- The coherent positive-time rank endpoint process referenced to time one. -/
def matrixBrownianRankRelativeL2 (i : Fin n) (t : Ioi (0:ℝ≥0)) : Lp ℝ 2 P :=
  if (1:ℝ≥0) ≤ t.val then matrixBrownianRankEndpointL2 hB hInd x₀ zero_lt_one (t.val-1) i
  else -matrixBrownianRankEndpointL2 hB hInd x₀ t.property (1-t.val) i

private theorem matrixBrownianRankEndpointL2_start_congr {a b : ℝ≥0} (h : a = b)
    (ha : 0 < a) (hb : 0 < b) (T : ℝ≥0) (i : Fin n) :
    matrixBrownianRankEndpointL2 hB hInd x₀ ha T i = matrixBrownianRankEndpointL2 hB hInd x₀ hb T i := by
  cases h
  rfl

/-- The difference of the referenced processes is the actual rank increment on each positive
interval, including intervals crossing the reference time. -/
theorem matrixBrownianRankRelativeL2_sub (i : Fin n) {u v : Ioi (0:ℝ≥0)} (huv : u.val ≤ v.val) :
    matrixBrownianRankRelativeL2 hB hInd x₀ i v - matrixBrownianRankRelativeL2 hB hInd x₀ i u =
      matrixBrownianRankEndpointL2 hB hInd x₀ u.property (v.val-u.val) i := by
  let s : ℝ≥0 := u.val
  let t : ℝ≥0 := v.val
  by_cases hu : (1:ℝ≥0) ≤ s
  · have hv := hu.trans huv
    have hTime : 1+(s-1) = s := add_tsub_cancel_of_le hu
    have hLen : s-1+(t-s) = t-1 := (add_comm _ _).trans (tsub_add_tsub_cancel huv hu)
    have hE := matrixBrownianRankEndpointL2_add hB hInd x₀ i (s:=1) zero_lt_one (s-1) (t-s)
    rw [hLen, matrixBrownianRankEndpointL2_start_congr hB hInd x₀ hTime _ u.property] at hE
    rw [matrixBrownianRankRelativeL2, matrixBrownianRankRelativeL2, ite_eq_left hu, ite_eq_left hv]
    change matrixBrownianRankEndpointL2 hB hInd x₀ zero_lt_one (t-1) i -
      matrixBrownianRankEndpointL2 hB hInd x₀ zero_lt_one (s-1) i = _
    rw [hE]
    abel
  · have hsu : s ≤ 1 := le_of_not_ge hu
    by_cases hv : (1:ℝ≥0) ≤ t
    · have hTime : s+(1-s) = 1 := add_tsub_cancel_of_le hsu
      have hLen : 1-s+(t-1) = t-s := (add_comm _ _).trans (tsub_add_tsub_cancel hv hsu)
      have hE := matrixBrownianRankEndpointL2_add hB hInd x₀ i u.property (1-s) (t-1)
      rw [hLen, matrixBrownianRankEndpointL2_start_congr hB hInd x₀ hTime _ zero_lt_one] at hE
      rw [matrixBrownianRankRelativeL2, matrixBrownianRankRelativeL2, ite_eq_left hv, ite_eq_right hu]
      change matrixBrownianRankEndpointL2 hB hInd x₀ zero_lt_one (t-1) i -
        (-matrixBrownianRankEndpointL2 hB hInd x₀ u.property (1-s) i) = _
      rw [hE]
      abel
    · have hvu : t ≤ 1 := le_of_not_ge hv
      have hTime : s+(t-s) = t := add_tsub_cancel_of_le huv
      have hLen : t-s+(1-t) = 1-s := (add_comm _ _).trans (tsub_add_tsub_cancel hvu huv)
      have hE := matrixBrownianRankEndpointL2_add hB hInd x₀ i u.property (t-s) (1-t)
      rw [hLen, matrixBrownianRankEndpointL2_start_congr hB hInd x₀ hTime _ v.property] at hE
      rw [matrixBrownianRankRelativeL2, matrixBrownianRankRelativeL2, ite_eq_right hu, ite_eq_right hv]
      change -matrixBrownianRankEndpointL2 hB hInd x₀ v.property (1-t) i -
        (-matrixBrownianRankEndpointL2 hB hInd x₀ u.property (1-s) i) = _
      rw [hE]
      abel

/-- The positive-time rank endpoint process has the Brownian `L²` distance law. -/
theorem dist_matrixBrownianRankRelativeL2 (i : Fin n) (u v : Ioi (0:ℝ≥0)) :
    dist (matrixBrownianRankRelativeL2 hB hInd x₀ i u) (matrixBrownianRankRelativeL2 hB hInd x₀ i v) =
      Real.sqrt (2/(n:ℝ) * dist u v) := by
  let X := matrixBrownianRankRelativeL2 hB hInd x₀ i
  have hForward (a b : Ioi (0:ℝ≥0)) (hab : a.val ≤ b.val) : dist (X a) (X b) =
      Real.sqrt (2/(n:ℝ) * dist a b) := by
    have hDist : dist a b = (↑(b.val-a.val : ℝ≥0) : ℝ) := by
      change dist a.val b.val = _
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.2 hab)), neg_sub,
        NNReal.coe_sub hab]
    rw [dist_comm (X a) (X b), dist_eq_norm, hDist]
    change ‖matrixBrownianRankRelativeL2 hB hInd x₀ i b - matrixBrownianRankRelativeL2 hB hInd x₀ i a‖ = _
    rw [matrixBrownianRankRelativeL2_sub _ _ _ _ hab, norm_matrixBrownianRankEndpointL2]
    congr 1
    ring
  change dist (X u) (X v) = _
  by_cases h : u.val ≤ v.val
  · exact hForward u v h
  · rw [dist_comm (X u) (X v), dist_comm u v]
    exact hForward v u (le_of_not_ge h)

/-- Completeness extends the `L²` path across the positive-time boundary. -/
theorem uniformContinuous_matrixBrownianRankRelativeL2 (i : Fin n) :
    UniformContinuous (matrixBrownianRankRelativeL2 hB hInd x₀ i) := by
  let c := 2/(n:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
  let δ := ε^2/(c+1)
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  refine ⟨δ,hδ,fun a b hab => ?_⟩
  rw [dist_matrixBrownianRankRelativeL2, Real.sqrt_lt' hε]
  change c * dist a b < ε^2
  calc
    _ ≤ (c+1)*dist a b := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) dist_nonneg
    _ < (c+1)*δ := mul_lt_mul_of_pos_left hab (by positivity)
    _ = _ := by unfold δ; field_simp

/-- Positive times are dense in the nonnegative time axis. -/
theorem dense_pos_nnreal : Dense (Ioi (0:ℝ≥0)) := by
  rw [dense_iff_closure_eq, closure_Ioi]
  exact Ici_bot

/-- `universalityperturbation2`: the continuous `L²` extension of the referenced rank process,
with its value at time zero subtracted. -/
def matrixBrownianRankZeroEndpointL2 (i : Fin n) (t : ℝ≥0) : Lp ℝ 2 P :=
  let X := dense_pos_nnreal.extend (matrixBrownianRankRelativeL2 hB hInd x₀ i)
  X t - X 0

@[simp] theorem matrixBrownianRankZeroEndpointL2_zero (i : Fin n) :
    matrixBrownianRankZeroEndpointL2 hB hInd x₀ i 0 = 0 := sub_self _

theorem continuous_matrixBrownianRankZeroEndpointL2 (i : Fin n) :
    Continuous (matrixBrownianRankZeroEndpointL2 hB hInd x₀ i) :=
  (dense_pos_nnreal.uniformContinuous_extend (uniformContinuous_matrixBrownianRankRelativeL2 hB hInd x₀ i)).continuous.sub
    continuous_const

/-- The time-zero extension has the previously constructed actual rank increments on
all positive-time intervals. -/
theorem matrixBrownianRankZeroEndpointL2_sub (i : Fin n) {u v : ℝ≥0} (hu : 0 < u) (huv : u ≤ v) :
    matrixBrownianRankZeroEndpointL2 hB hInd x₀ i v - matrixBrownianRankZeroEndpointL2 hB hInd x₀ i u =
      matrixBrownianRankEndpointL2 hB hInd x₀ hu (v-u) i := by
  let F := dense_pos_nnreal.extend (matrixBrownianRankRelativeL2 hB hInd x₀ i)
  have hU := uniformContinuous_matrixBrownianRankRelativeL2 hB hInd x₀ i
  have hv : 0 < v := hu.trans_le huv
  have heU : F u = matrixBrownianRankRelativeL2 hB hInd x₀ i ⟨u,hu⟩ :=
    dense_pos_nnreal.extend_of_ind hU ⟨u,hu⟩
  have heV : F v = matrixBrownianRankRelativeL2 hB hInd x₀ i ⟨v,hv⟩ :=
    dense_pos_nnreal.extend_of_ind hU ⟨v,hv⟩
  change (F v-F 0) - (F u-F 0) = _
  rw [sub_sub_sub_cancel_right, heV, heU]
  exact matrixBrownianRankRelativeL2_sub hB hInd x₀ i huv

end ZeroTime

end LevyProbe
