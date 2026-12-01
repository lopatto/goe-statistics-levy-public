module

public import Gaussian.ShortRangeOmittedBoundary
public import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.MeasureTheory.Measure.Real

/-! Exact masses and partitions of consecutive middle-rank quantile cells. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped Interval

namespace LevyProbe

/-- The cell corresponding to the rank at its upper quantile endpoint. -/
def shortRangeQuantileCell (γ : ℤ → ℝ) (j : ℤ) : Set ℝ :=
  Ioc (γ (j-1)) (γ j)

theorem measurableSet_shortRangeQuantileCell (γ : ℤ → ℝ) (j : ℤ) :
    MeasurableSet (shortRangeQuantileCell γ j) := measurableSet_Ioc

theorem pairwiseDisjoint_shortRangeQuantileCell {γ : ℤ → ℝ} (hγ : Monotone γ) :
    Pairwise (Disjoint on shortRangeQuantileCell γ) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h : γ i ≤ γ (j-1) := hγ (by omega)
    apply Set.disjoint_left.2
    intro x hx hx'
    exact hx'.1.not_ge (hx.2.trans h)
  · have h : γ j ≤ γ (i-1) := hγ (by omega)
    apply Set.disjoint_left.2
    intro x hx hx'
    exact hx.1.not_ge (hx'.2.trans h)

/-- All cells whose upper ranks lie in `(a,b]` form exactly the spatial interval
between the two classical ranks. -/
theorem biUnion_shortRangeQuantileCell_eq {γ : ℤ → ℝ} (hγ : Monotone γ) (a b : ℤ) :
    (⋃ j ∈ (Finset.Ioc a b), shortRangeQuantileCell γ j) = Ioc (γ a) (γ b) := by
  rw [← hγ.biUnion_Ico_Ioc_map_succ a b]
  ext z
  simp only [mem_iUnion,Finset.mem_Ioc,mem_Ico,shortRangeQuantileCell]
  constructor
  · rintro ⟨j,⟨ha,hb⟩,hz⟩
    have hsucc : Order.succ (j-1) = j := by rw [Order.succ_eq_add_one]; omega
    exact ⟨j-1,⟨by omega,by omega⟩,hsucc.symm ▸ hz⟩
  · rintro ⟨j,⟨ha,hb⟩,hz⟩
    have hsucc : Order.succ j = j+1 := Order.succ_eq_add_one j
    refine ⟨j+1,⟨by omega,by omega⟩,?_⟩
    rw [show j+1-1 = j by omega,← hsucc]
    exact hz

/-- Consecutive exact middle-rank CDF values give mass exactly `1/N` in each cell. -/
theorem measureReal_shortRangeQuantileCell {γ : ℤ → ℝ} (hγ : Monotone γ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (j : ℤ) {N p : ℝ}
    (hLo : μ.real (Iic (γ (j-1))) = p+((j-1:ℤ):ℝ)/N)
    (hHi : μ.real (Iic (γ j)) = p+(j:ℝ)/N) :
    μ.real (shortRangeQuantileCell γ j) = N⁻¹ := by
  have hSet : shortRangeQuantileCell γ j = Iic (γ j) \ Iic (γ (j-1)) := by
    ext x
    simp [shortRangeQuantileCell,and_comm]
  rw [hSet,MeasureTheory.measureReal_sdiff (Iic_subset_Iic.2 (hγ (show j-1 ≤ j by omega))) measurableSet_Iic,
    hHi,hLo,Int.cast_sub,Int.cast_one,sub_div,one_div]
  ring

/-- A local density representation identifies interval masses with the corresponding
real density integrals. -/
theorem measureReal_Ioc_eq_intervalIntegral_density {μ : Measure ℝ} {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hρPos : ∀ x, 0 ≤ ρ x) {a b : ℝ} (hab : a ≤ b)
    (hRep : μ.restrict (Ioc a b) =
      (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Ioc a b)) :
    μ.real (Ioc a b) = ∫ x in a..b, ρ x := by
  let D := volume.withDensity (fun x => ENNReal.ofReal (ρ x))
  have h := setIntegral_withDensity_eq_setIntegral_toReal_smul
    (μ:=volume) (hρ.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
    (fun _ : ℝ => (1:ℝ)) (s:=Ioc a b) measurableSet_Ioc
  simp only [ENNReal.toReal_ofReal (hρPos _),smul_eq_mul,mul_one] at h
  rw [intervalIntegral.integral_of_le hab,← h]
  change μ.real (Ioc a b) = ∫ x, (1:ℝ) ∂D.restrict (Ioc a b)
  rw [← hRep]
  simp

/-- A positive lower density bound controls the width of each matched cell by its mass
divided by that lower bound. -/
theorem shortRangeQuantileCell_width_le_of_density {μ : Measure ℝ} {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hρPos : ∀ x, 0 ≤ ρ x) {a b c : ℝ} (hab : a ≤ b)
    (hc : 0 < c) (hCont : ContinuousOn ρ (Icc a b))
    (hLow : ∀ x ∈ Ioc a b, c ≤ ρ x)
    (hRep : μ.restrict (Ioc a b) =
      (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Ioc a b)) :
    b-a ≤ μ.real (Ioc a b)/c := by
  have hint : IntervalIntegrable ρ volume a b := hCont.intervalIntegrable_of_Icc hab
  have h := setIntegral_mono_on (integrable_const c) hint.1 measurableSet_Ioc hLow
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul,← intervalIntegral.integral_of_le hab,
    ← measureReal_Ioc_eq_intervalIntegral_density hρ hρPos hab hRep] at h
  exact (le_div_iff₀ hc).2 h

end LevyProbe
