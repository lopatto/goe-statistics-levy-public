module

public import Gaussian.MatrixBrownianRankEndpointLaw
import TauCeti.MeasureTheory.Constructions.Pi

/-! The joint Gaussian law of rank sums on adjacent deterministic time intervals. -/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace LevyProbe

/-- The concatenation of shifted dyadic refinements of successive intervals of `t`. -/
def matrixBrownianRankBlockTime (t : ℕ → ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  let a := j / 2^k
  matrixBrownianShiftedDyadicTime (t a) (t (a+1) - t a) k (j % 2^k)

/-- A local dyadic node has its original time in the concatenation, including the
common endpoint of the two consecutive intervals. -/
theorem matrixBrownianRankBlockTime_apply (t : ℕ → ℝ≥0) (ht : Monotone t)
    (k a b : ℕ) (hb : b ≤ (2:ℕ)^k) :
    matrixBrownianRankBlockTime t k (b + 2^k * a) =
      matrixBrownianShiftedDyadicTime (t a) (t (a+1) - t a) k b := by
  have hq : 0 < (2:ℕ)^k := by positivity
  unfold matrixBrownianRankBlockTime
  rw [Nat.add_mul_div_left _ _ hq, Nat.add_mul_mod_self_left]
  by_cases h : b < 2^k
  · rw [Nat.div_eq_of_lt h, zero_add, Nat.mod_eq_of_lt h]
  · have he : b = 2^k := le_antisymm hb (Nat.le_of_not_lt h)
    rw [he, Nat.div_self hq, Nat.mod_self, add_comm 1 a, matrixBrownianShiftedDyadicTime,
      matrixBrownianShiftedDyadicTime, matrixBrownianDyadicTime_zero, matrixBrownianDyadicTime_last,
      add_zero, add_tsub_cancel_of_le (ht (Nat.le_succ a))]

theorem monotone_matrixBrownianRankBlockTime (t : ℕ → ℝ≥0) (ht : Monotone t) (k : ℕ) :
    Monotone (matrixBrownianRankBlockTime t k) := by
  apply monotone_nat_of_le_succ
  intro j
  let a := j / 2^k
  let b := j % 2^k
  have hj : j = b + 2^k*a := (Nat.mod_add_div j (2^k)).symm
  have hNext : j+1 = (b+1)+2^k*a := by
    calc
      j+1 = (b+2^k*a)+1 := congrArg (· + 1) hj
      _ = _ := by ac_rfl
  have hb : b < 2^k := Nat.mod_lt _ (by positivity)
  let v := matrixBrownianShiftedDyadicTime (t a) (t (a+1) - t a) k
  calc
    matrixBrownianRankBlockTime t k j = v b :=
      (congrArg _ hj).trans (matrixBrownianRankBlockTime_apply t ht k a b hb.le)
    _ ≤ v (b+1) := monotone_matrixBrownianShiftedDyadicTime _ _ _ (Nat.le_succ b)
    _ = matrixBrownianRankBlockTime t k (j+1) :=
      ((congrArg _ hNext).trans (matrixBrownianRankBlockTime_apply t ht k a (b+1) hb)).symm

/-- `universalityperturbation2`: adjacent intervals have jointly independent rank sums
on their shifted dyadic grids, even when the coarse intervals have unequal lengths. -/
theorem hasLaw_matrixBrownianRankDyadicBlockSums {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hB : ∀ ij, IsBrownianReal (B ij) P)
    (hInd : iIndepFun (fun ij ω t => B ij t ω) P) (H₀ : Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (m k : ℕ) :
    HasLaw (fun ω (a : Fin m) => matrixBrownianRankDyadicSum B H₀ (t a.val)
      (t (a.val+1) - t a.val) k ω)
      (Measure.pi fun a : Fin m => Measure.pi fun _ : Fin n =>
        gaussianReal 0 (2 * (t (a.val+1) - t a.val) / (n : ℝ≥0))) P := by
  let q : ℕ := 2^k
  let u := matrixBrownianRankBlockTime t k
  let e : Fin m × Fin q ≃ Fin (m*q) := finProdFinEquiv
  let v (j : Fin (m*q)) : ℝ≥0 := 2 * (u (j.val+1) - u j.val) / (n : ℝ≥0)
  let μ (j : Fin (m*q)) := Measure.pi fun _ : Fin n => gaussianReal 0 (v j)
  let Z (ω : Ω) (j : Fin (m*q)) := matrixBrownianRankIncrement B H₀ (u j.val) (u (j.val+1)) ω
  have hZ : HasLaw Z (Measure.pi μ) P := by
    have h := hasLaw_matrixBrownianRankIncrement_grid_prefix hB hInd H₀ u
      (monotone_matrixBrownianRankBlockTime t ht k) (m*q)
    change HasLaw Z (Measure.pi fun j : Fin (m*q) => Measure.pi fun _ : Fin n => gaussianReal 0
      (⟨2 * ↑(u (j.val+1) - u j.val : ℝ≥0) / (n : ℝ), by positivity⟩ : NNReal)) P at h
    have hv (j : Fin (m*q)) : (⟨2 * ↑(u (j.val+1) - u j.val : ℝ≥0) / (n : ℝ), by positivity⟩ : NNReal) = v j := by
      apply NNReal.eq
      rfl
    simpa only [hv] using h
  have hReindex := (measurePreserving_piCongrLeft μ e).symm.hasLaw.comp hZ
  have hCurry := (TauCeti.measurePreserving_curry (fun (a : Fin m) (b : Fin q) => μ (e (a,b)))).hasLaw
  let W (ω : Ω) (a : Fin m) (b : Fin q) := Z ω (e (a,b))
  let μ' (a : Fin m) := Measure.pi fun b : Fin q => μ (e (a,b))
  have hW : HasLaw W (Measure.pi μ') P := by
    apply (hCurry.comp hReindex).congr
    exact ae_of_all _ fun ω => funext fun a => funext fun b =>
      (Equiv.piCongrLeft_symm_apply _ e (Z ω) (a,b)).symm
  let S (p : Fin q → Fin n → ℝ) (i : Fin n) := ∑ b, p b i
  have hS : Measurable S := Measurable.of_eval fun i => Finset.measurable_sum _ fun b _ =>
    (measurable_pi_apply i).comp (measurable_pi_apply b)
  let ν (a : Fin m) := Measure.pi fun _ : Fin n => gaussianReal 0
    (2 * (t (a.val+1)-t a.val) / (n : ℝ≥0))
  let F (p : Fin m → Fin q → Fin n → ℝ) (a : Fin m) := S (p a)
  have hStart (a : Fin m) (b : Fin q) : u (e (a,b)).val =
      matrixBrownianShiftedDyadicTime (t a.val) (t (a.val+1)-t a.val) k b.val :=
    matrixBrownianRankBlockTime_apply t ht k a.val b.val b.isLt.le
  have hEnd (a : Fin m) (b : Fin q) : u ((e (a,b)).val+1) =
      matrixBrownianShiftedDyadicTime (t a.val) (t (a.val+1)-t a.val) k (b.val+1) := by
    have he : (e (a,b)).val+1 = (b.val+1)+2^k*a.val := by change b.val+2^k*a.val+1 = _; ac_rfl
    exact (congrArg u he).trans
      (matrixBrownianRankBlockTime_apply t ht k a.val (b.val+1) (Nat.succ_le_of_lt b.isLt))
  have hMap (a : Fin m) : (μ' a).map S = ν a := by
    have h := map_sum_pi_centeredNormalRows (κ := Fin n) (fun b : Fin q => v (e (a,b)))
    change (μ' a).map S = _ at h
    have hStep (b : Fin q) : v (e (a,b)) = 2 * ((t (a.val+1)-t a.val) / (2:ℝ≥0)^k) / (n : ℝ≥0) := by
      unfold v
      rw [hStart, hEnd, matrixBrownianShiftedDyadicTime, matrixBrownianShiftedDyadicTime,
        add_tsub_add_eq_tsub_left, matrixBrownianDyadicTime_step _ b.isLt]
    have hVar : (∑ b : Fin q, v (e (a,b))) = 2 * (t (a.val+1)-t a.val) / (n : ℝ≥0) := by
      simp_rw [hStep]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      change (((2:ℕ)^k : ℕ) : ℝ≥0) * (2 * ((t (a.val+1) - t a.val)/(2:ℝ≥0)^k) / (n:ℝ≥0)) = _
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, mul_left_comm, mul_div_cancel₀ _ (by positivity)]
    rw [h, hVar]
  have hF : HasLaw F (Measure.pi ν) (Measure.pi μ') := by
    refine ⟨(Measurable.of_eval fun a => hS.comp (measurable_pi_apply a)).aemeasurable, ?_⟩
    have hSigma (a : Fin m) : SigmaFinite ((μ' a).map S) := by rw [hMap]; infer_instance
    rw [show F = fun p a => S (p a) from rfl, Measure.pi_map_pi (fun _ => hS.aemeasurable)]
    simp_rw [hMap]
  refine (hF.comp hW).congr (ae_of_all _ fun ω => funext fun a => funext fun i => ?_)
  let w := matrixBrownianShiftedDyadicTime (t a.val) (t (a.val+1)-t a.val) k
  change matrixBrownianRankDyadicSum B H₀ (t a.val) (t (a.val+1)-t a.val) k ω i =
    ∑ b : Fin q, matrixBrownianRankIncrement B H₀ (u (e (a,b)).val) (u ((e (a,b)).val+1)) ω i
  simp_rw [hStart, hEnd]
  exact (Fin.sum_univ_eq_sum_range
    (fun b : ℕ => matrixBrownianRankIncrement B H₀ (w b) (w (b+1)) ω i) q).symm

end LevyProbe
