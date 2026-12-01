module

public import Gaussian.BrownianDyadicTimes
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Deterministic continuous extension from geometric Brownian dyadic edge control. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace LevyProbe

/-- Read the dyadic approximation of a time on the countable carrier. -/
def brownianDyadicValue {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S)
    (f : S → ℝ) (d : ℕ) (t : ℝ≥0) : ℝ :=
  f ⟨brownianDyadicApprox d t,hS (brownianDyadicTime_mem d (brownianDyadicFloor d t))⟩

/-- The dyadic limit is measurable at every deterministic time. -/
def brownianDyadicExtension {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S)
    (f : S → ℝ) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun d => brownianDyadicValue hS f d t)

theorem measurable_brownianDyadicExtension {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S) (t : ℝ≥0) :
    Measurable (fun f : S → ℝ => brownianDyadicExtension hS f t) := by
  let time (d : ℕ) : S :=
    ⟨brownianDyadicApprox d t,hS (brownianDyadicTime_mem d (brownianDyadicFloor d t))⟩
  have hEval (d : ℕ) : Measurable (fun f : S → ℝ => f (time d)) :=
    measurable_pi_apply (time d)
  exact (StronglyMeasurable.limUnder fun d => (hEval d).stronglyMeasurable).measurable

/-- Adjacent-edge control on one integer horizon. -/
def BrownianDyadicEdgeBound {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S)
    (f : S → ℝ) (K : ℕ) (C : ℝ) : Prop :=
  ∀ (d k : ℕ), k < (K+1)*2^d →
    |f ⟨brownianDyadicTime d (k+1),hS (brownianDyadicTime_mem d (k+1))⟩-
      f ⟨brownianDyadicTime d k,hS (brownianDyadicTime_mem d k)⟩|
      ≤ C*(9/10:ℝ)^d

private theorem brownianDyadicValue_step {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S)
    (f : S → ℝ) {K : ℕ} {C : ℝ} (hC : 0 ≤ C) (hE : BrownianDyadicEdgeBound hS f K C)
    (d : ℕ) {t : ℝ≥0} (ht : t ≤ K) :
    dist (brownianDyadicValue hS f d t) (brownianDyadicValue hS f (d+1) t) ≤ C*(9/10:ℝ)^d := by
  let k := brownianDyadicFloor d t
  have hParent : f ⟨brownianDyadicTime (d+1) (2*k),hS (brownianDyadicTime_mem _ _)⟩ =
      brownianDyadicValue hS f d t :=
    congrArg f (Subtype.ext (brownianDyadicTime_succ_even d k))
  have hNext (l : ℕ) (he : brownianDyadicFloor (d+1) t = l) :
      brownianDyadicValue hS f (d+1) t = f ⟨brownianDyadicTime (d+1) l,hS (brownianDyadicTime_mem _ _)⟩ :=
    congrArg f (Subtype.ext (congrArg (brownianDyadicTime (d+1)) he))
  rcases brownianDyadicFloor_succ d t with h|h
  · rw [hNext (2*k) h,hParent,dist_self]
    positivity
  · have hK := Nat.mul_le_mul_left 2 (brownianDyadicFloor_le d K ht)
    have hPower : 0 < (2:ℕ)^d := by positivity
    have hIndex : 2*k < (K+1)*2^(d+1) := by
      change 2*brownianDyadicFloor d t < _
      rw [show (K+1)*2^(d+1) = 2*(K*2^d)+2*(2^d) by rw [pow_succ]; ring]
      omega
    have hB := hE (d+1) (2*k) hIndex
    rw [hParent,← hNext _ h] at hB
    rw [Real.dist_eq,abs_sub_comm]
    have hPow : (9/10:ℝ)^(d+1) ≤ (9/10:ℝ)^d := by
      rw [pow_succ]
      nlinarith only [pow_nonneg (by norm_num : 0 ≤ (9/10:ℝ)) d]
    exact hB.trans (mul_le_mul_of_nonneg_left hPow hC)

/-- Summing the geometric edge bounds gives convergence of the left samples
and a quantitative error uniform over the prescribed horizon. -/
theorem tendsto_brownianDyadicValue_of_edges {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S)
    (f : S → ℝ) {K : ℕ} {C : ℝ} (hC : 0 ≤ C) (hE : BrownianDyadicEdgeBound hS f K C)
    {t : ℝ≥0} (ht : t ≤ K) :
    Tendsto (fun d => brownianDyadicValue hS f d t) atTop (𝓝 (brownianDyadicExtension hS f t)) ∧
      ∀ d, dist (brownianDyadicValue hS f d t) (brownianDyadicExtension hS f t) ≤ 10*C*(9/10:ℝ)^d := by
  let u (d : ℕ) := brownianDyadicValue hS f d t
  have hTail (a b : ℕ) (hab : a ≤ b) :
      dist (u a) (u b) ≤ 10*C*((9/10:ℝ)^a-(9/10:ℝ)^b) := by
    induction b with
    | zero =>
      have he : a = 0 := by omega
      rw [he,dist_self,sub_self,mul_zero]
    | succ b ih =>
      by_cases hab' : a ≤ b
      · calc
          _ ≤ dist (u a) (u b)+dist (u b) (u (b+1)) := dist_triangle _ _ _
          _ ≤ 10*C*((9/10:ℝ)^a-(9/10:ℝ)^b)+C*(9/10:ℝ)^b :=
            add_le_add (ih hab') (brownianDyadicValue_step hS f hC hE b ht)
          _ = _ := by rw [pow_succ]; ring
      · have he : a = b+1 := by omega
        rw [he,dist_self,sub_self,mul_zero]
  have hBound (a b : ℕ) (hab : a ≤ b) : dist (u a) (u b) ≤ 10*C*(9/10:ℝ)^a :=
    (hTail a b hab).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  have hZero : Tendsto (fun a : ℕ => 10*C*(9/10:ℝ)^a) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (9/10:ℝ)) (by norm_num)).const_mul (10*C)
  obtain ⟨l,hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ hBound hZero)
  have hL' : Tendsto u atTop (𝓝 (brownianDyadicExtension hS f t)) := by
    change Tendsto u atTop (𝓝 (limUnder atTop u))
    rwa [hL.limUnder_eq]
  refine ⟨hL',fun d => ?_⟩
  exact le_of_tendsto (tendsto_const_nhds.dist hL') ((eventually_ge_atTop d).mono fun b hb => hBound d b hb)

private theorem brownianDyadicValue_close {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S)
    (f : S → ℝ) {K : ℕ} {C : ℝ} (hC : 0 ≤ C) (hE : BrownianDyadicEdgeBound hS f K C)
    {d : ℕ} {s t : ℝ≥0} (hs : s ≤ K) (ht : t ≤ K) (h : dist s t < (1/2:ℝ)^d) :
    dist (brownianDyadicValue hS f d s) (brownianDyadicValue hS f d t) ≤ C*(9/10:ℝ)^d := by
  have hClose := brownianDyadicFloor_natDist_le_one (d:=d) (s:=s) (t:=t) h
  let i := brownianDyadicFloor d s
  let j := brownianDyadicFloor d t
  have hi : i < (K+1)*2^d := by
    have hK := brownianDyadicFloor_le d K hs
    have hp : 0 < (2:ℕ)^d := by positivity
    change brownianDyadicFloor d s < _
    rw [Nat.add_mul,one_mul]
    omega
  have hj : j < (K+1)*2^d := by
    have hK := brownianDyadicFloor_le d K ht
    have hp : 0 < (2:ℕ)^d := by positivity
    change brownianDyadicFloor d t < _
    rw [Nat.add_mul,one_mul]
    omega
  have hCases : i=j ∨ j=i+1 ∨ i=j+1 := by
    change Nat.dist i j ≤ 1 at hClose
    rcases le_total i j with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hClose
      omega
    · rw [Nat.dist_eq_sub_of_le_right h] at hClose
      omega
  change |f ⟨brownianDyadicTime d i,hS (brownianDyadicTime_mem _ _)⟩-
    f ⟨brownianDyadicTime d j,hS (brownianDyadicTime_mem _ _)⟩| ≤ _
  rcases hCases with h | h | h
  · have he : (⟨brownianDyadicTime d i,hS (brownianDyadicTime_mem _ _)⟩ : S) =
        ⟨brownianDyadicTime d j,hS (brownianDyadicTime_mem _ _)⟩ :=
      Subtype.ext (congrArg (brownianDyadicTime d) h)
    rw [he,sub_self,abs_zero]
    positivity
  · have he : (⟨brownianDyadicTime d j,hS (brownianDyadicTime_mem _ _)⟩ : S) =
        ⟨brownianDyadicTime d (i+1),hS (brownianDyadicTime_mem _ _)⟩ :=
      Subtype.ext (congrArg (brownianDyadicTime d) h)
    rw [he,abs_sub_comm]
    exact hE d i hi
  · have he : (⟨brownianDyadicTime d i,hS (brownianDyadicTime_mem _ _)⟩ : S) =
        ⟨brownianDyadicTime d (j+1),hS (brownianDyadicTime_mem _ _)⟩ :=
      Subtype.ext (congrArg (brownianDyadicTime d) h)
    rw [he]
    exact hE d j hj

/-- The limit is continuous on the entire nonnegative axis once every
integer horizon has its own finite edge constant. -/
theorem continuous_brownianDyadicExtension_of_edges {S : Set ℝ≥0} (hS : brownianDyadicTimes ⊆ S)
    (f : S → ℝ) (hE : ∀ K : ℕ, ∃ C : ℝ≥0, BrownianDyadicEdgeBound hS f K C) :
    Continuous (brownianDyadicExtension hS f) := by
  apply continuous_iff_continuousAt.2
  intro t
  obtain ⟨K,hK⟩ := exists_nat_gt ((t:ℝ)+1)
  have ht : t ≤ (K:ℝ≥0) := by
    apply NNReal.coe_le_coe.1
    push_cast
    linarith only [hK]
  obtain ⟨C,hC⟩ := hE K
  apply Metric.continuousAt_iff.2
  intro ε hε
  have hZero : Tendsto (fun d : ℕ => 21*(C:ℝ)*(9/10:ℝ)^d) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (9/10:ℝ)) (by norm_num)).const_mul (21*(C:ℝ))
  obtain ⟨d,hd⟩ := (hZero.eventually_lt_const hε).exists
  refine ⟨min 1 ((1/2:ℝ)^d),by positivity,?_⟩
  intro s hs
  have hs₀ : dist s t < 1 := hs.trans_le (min_le_left _ _)
  have hs₁ : dist s t < (1/2:ℝ)^d := hs.trans_le (min_le_right _ _)
  have hsK : s ≤ (K:ℝ≥0) := by
    apply NNReal.coe_le_coe.1
    push_cast
    change |(s:ℝ)-(t:ℝ)| < 1 at hs₀
    have h := (abs_lt.mp hs₀).2
    linarith only [h,hK]
  let u := brownianDyadicValue hS f d
  let v := brownianDyadicExtension hS f
  have h1 := (tendsto_brownianDyadicValue_of_edges hS f (NNReal.coe_nonneg C) hC hsK).2 d
  have h2 := (tendsto_brownianDyadicValue_of_edges hS f (NNReal.coe_nonneg C) hC ht).2 d
  have h3 := brownianDyadicValue_close hS f (NNReal.coe_nonneg C) hC hsK ht hs₁
  calc
    dist (v s) (v t) ≤ dist (v s) (u s)+dist (u s) (v t) := dist_triangle _ _ _
    _ ≤ 10*(C:ℝ)*(9/10:ℝ)^d+(C*(9/10:ℝ)^d+10*(C:ℝ)*(9/10:ℝ)^d) := by
      rw [dist_comm (v s) (u s)]
      exact add_le_add h1 ((dist_triangle (u s) (u t) (v t)).trans (add_le_add h3 h2))
    _ = 21*(C:ℝ)*(9/10:ℝ)^d := by ring
    _ < ε := hd

end LevyProbe
