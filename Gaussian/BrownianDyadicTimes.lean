module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A single countable nested dyadic grid for the entire nonnegative time axis. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace LevyProbe

/-- The `k`th time of mesh `2⁻ᵈ` on the whole nonnegative axis. -/
def brownianDyadicTime (d k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^d

@[simp] theorem coe_brownianDyadicTime (d k : ℕ) :
    (brownianDyadicTime d k:ℝ) = (k:ℝ)/(2:ℝ)^d := by
  simp [brownianDyadicTime]

/-- The countable native time set for the Gaussian projective law. -/
def brownianDyadicTimes : Set ℝ≥0 :=
  range (fun p : ℕ × ℕ => brownianDyadicTime p.1 p.2)

instance : Countable brownianDyadicTimes := (Set.countable_range _).to_subtype

theorem brownianDyadicTime_mem (d k : ℕ) : brownianDyadicTime d k ∈ brownianDyadicTimes :=
  ⟨(d,k),rfl⟩

/-- Left dyadic approximation for an arbitrary nonnegative time. -/
def brownianDyadicFloor (d : ℕ) (t : ℝ≥0) : ℕ := ⌊(t:ℝ)*(2:ℝ)^d⌋₊

def brownianDyadicApprox (d : ℕ) (t : ℝ≥0) : ℝ≥0 := brownianDyadicTime d (brownianDyadicFloor d t)

theorem brownianDyadicApprox_le (d : ℕ) (t : ℝ≥0) : brownianDyadicApprox d t ≤ t := by
  rw [← NNReal.coe_le_coe]
  change (brownianDyadicTime d (brownianDyadicFloor d t):ℝ) ≤ t
  rw [coe_brownianDyadicTime,div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

theorem sub_brownianDyadicApprox_lt (d : ℕ) (t : ℝ≥0) :
    (t:ℝ)-(brownianDyadicApprox d t:ℝ) < (1/2:ℝ)^d := by
  have hPow : 0 < (2:ℝ)^d := by positivity
  have h := Nat.lt_floor_add_one ((t:ℝ)*(2:ℝ)^d)
  dsimp only [brownianDyadicApprox]
  rw [coe_brownianDyadicTime,sub_lt_iff_lt_add,one_div_pow,← add_div,lt_div_iff₀ hPow]
  simpa only [brownianDyadicFloor,add_comm] using h

theorem tendsto_brownianDyadicApprox (t : ℝ≥0) :
    Tendsto (fun d => brownianDyadicApprox d t) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hBound (d : ℕ) : dist (brownianDyadicApprox d t) t ≤ (1/2:ℝ)^d := by
    change |(brownianDyadicApprox d t:ℝ)-(t:ℝ)| ≤ _
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (brownianDyadicApprox_le d t)))]
    exact (sub_brownianDyadicApprox_lt d t).le
  exact squeeze_zero (fun _ => dist_nonneg) hBound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem brownianDyadicFloor_le (d K : ℕ) {t : ℝ≥0} (ht : t ≤ K) :
    brownianDyadicFloor d t ≤ K*2^d := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

theorem brownianDyadicTime_succ_even (d k : ℕ) :
    brownianDyadicTime (d+1) (2*k) = brownianDyadicTime d k := by
  apply NNReal.eq
  rw [coe_brownianDyadicTime,coe_brownianDyadicTime]
  push_cast
  rw [pow_succ]
  field_simp

/-- A refinement has one of the two children of the coarser left endpoint. -/
theorem brownianDyadicFloor_succ (d : ℕ) (t : ℝ≥0) :
    brownianDyadicFloor (d+1) t = 2*brownianDyadicFloor d t ∨
      brownianDyadicFloor (d+1) t = 2*brownianDyadicFloor d t+1 := by
  let x := (t:ℝ)*(2:ℝ)^d
  have hx : 0 ≤ x := by dsimp [x]; positivity
  let k := brownianDyadicFloor d t
  let l := brownianDyadicFloor (d+1) t
  have hk₁ : (k:ℝ) ≤ x := Nat.floor_le hx
  have hk₂ : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  have he : (t:ℝ)*(2:ℝ)^(d+1) = 2*x := by dsimp [x]; rw [pow_succ]; ring
  have hl₁ : 2*k ≤ l := by
    change 2*k ≤ ⌊(t:ℝ)*(2:ℝ)^(d+1)⌋₊
    apply Nat.le_floor
    rw [he]
    push_cast
    linarith only [hk₁]
  have hl₂ : l < 2*k+2 := by
    have h : (l:ℝ) ≤ 2*x := by
      rw [← he]
      exact Nat.floor_le (by positivity)
    exact_mod_cast (show (l:ℝ) < 2*(k:ℝ)+2 by linarith only [hk₂,h])
  change l = 2*k ∨ l = 2*k+1
  omega

/-- Equal or adjacent floor cells suffice to compare two sufficiently close times. -/
theorem brownianDyadicFloor_natDist_le_one {d : ℕ} {s t : ℝ≥0}
    (h : |(s:ℝ)-(t:ℝ)| < (1/2:ℝ)^d) :
    Nat.dist (brownianDyadicFloor d s) (brownianDyadicFloor d t) ≤ 1 := by
  have hd : 0 < (2:ℝ)^d := by positivity
  have h' : |((s:ℝ)-(t:ℝ))*(2:ℝ)^d| < 1 := by
    rw [abs_mul,abs_of_pos hd]
    apply (lt_div_iff₀ hd).1
    simpa only [one_div_pow] using h
  rw [abs_lt,sub_mul] at h'
  let u := (s:ℝ)*(2:ℝ)^d
  let v := (t:ℝ)*(2:ℝ)^d
  let i := brownianDyadicFloor d s
  let j := brownianDyadicFloor d t
  have hi : (i:ℝ) ≤ u := Nat.floor_le (by positivity)
  have hi' : u < (i:ℝ)+1 := Nat.lt_floor_add_one u
  have hj : (j:ℝ) ≤ v := Nat.floor_le (by positivity)
  have hj' : v < (j:ℝ)+1 := Nat.lt_floor_add_one v
  change -1 < u-v ∧ u-v < 1 at h'
  have hij : i < j+2 := by exact_mod_cast (show (i:ℝ) < (j:ℝ)+2 by linarith only [hi,hj',h'.2])
  have hji : j < i+2 := by exact_mod_cast (show (j:ℝ) < (i:ℝ)+2 by linarith only [hj,hi',h'.1])
  change Nat.dist i j ≤ 1
  rcases le_total i j with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_eq_sub_of_le_right h]
    omega

end LevyProbe
