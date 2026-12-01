module

public import Gaussian.ShortRangeQuantileCells
public import Gaussian.ShortRangeOmittedDensityScales

/-! Exact cumulative ranks supply the left and right cutoff masses and their radii. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval ENNReal

namespace LevyProbe

theorem restrict_eq_of_restrict_eq_on_subset {μ ν : Measure ℝ} {S U : Set ℝ}
    (h : μ.restrict U = ν.restrict U) (hS : MeasurableSet S) (hSub : S ⊆ U) :
    μ.restrict S = ν.restrict S := by
  have hh := congrArg (fun ν : Measure ℝ => ν.restrict S) h
  simpa only [Measure.restrict_restrict hS,inter_eq_left.2 hSub] using hh

/-- Only the bulk density representation is needed to remove an endpoint singleton.
Atoms outside that interval are allowed, as for the time-zero interpolation reference. -/
theorem shortRange_measure_singleton_zero_of_local_density
    {μ : Measure ℝ} {U : Set ℝ} {d : ℝ → ℝ≥0∞} {x : ℝ}
    (hRep : μ.restrict U = (volume.withDensity d).restrict U) (hx : x ∈ U) : μ {x} = 0 := by
  have hS : ({x}:Set ℝ) ⊆ U := singleton_subset_iff.2 hx
  have h := restrict_eq_of_restrict_eq_on_subset hRep (measurableSet_singleton x) hS
  have he := congrArg (fun ν : Measure ℝ => ν univ) h
  rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ] at he
  exact he.trans (withDensity_absolutelyContinuous volume d (measure_singleton x))

/-- Exact middle-rank cumulative values turn the integral between classical locations
into the difference of the ranks divided by the array size. -/
theorem intervalIntegral_density_eq_quantile_rank_difference
    {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℤ → ℝ} (hγ : Monotone γ)
    {i j : ℤ} (hij : i ≤ j) {N p : ℝ}
    (hi : μ.real (Iic (γ i)) = p+(i:ℝ)/N)
    (hj : μ.real (Iic (γ j)) = p+(j:ℝ)/N)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hρPos : ∀ x, 0 ≤ ρ x)
    (hRep : μ.restrict (Ioc (γ i) (γ j)) =
      (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Ioc (γ i) (γ j))) :
    (∫ x in γ i..γ j, ρ x) = ((j-i:ℤ):ℝ)/N := by
  have hSet : Ioc (γ i) (γ j) = Iic (γ j) \ Iic (γ i) := by
    ext x
    simp [and_comm]
  rw [← measureReal_Ioc_eq_intervalIntegral_density hρ hρPos (hγ hij) hRep,hSet,
    measureReal_sdiff (Iic_subset_Iic.2 (hγ hij)) measurableSet_Iic,hi,hj,Int.cast_sub,sub_div]
  ring

/-- The central classical interval has exactly `k/N` mass on each side of its center.
An upper density bound then gives its two cutoff separations. -/
theorem shortRange_quantile_cutoff_equal_masses_and_radii
    (μ : Measure ℝ) [IsFiniteMeasure μ] {γ : ℤ → ℝ} (hγ : Monotone γ)
    (i : ℤ) {k : ℤ} (hk : 0 < k) {N p C : ℝ} (hC : 0 < C)
    (hLo : μ.real (Iic (γ (i-k))) = p+((i-k:ℤ):ℝ)/N)
    (hMid : μ.real (Iic (γ i)) = p+(i:ℝ)/N)
    (hHi : μ.real (Iic (γ (i+k))) = p+((i+k:ℤ):ℝ)/N)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hρPos : ∀ x, 0 ≤ ρ x)
    (hCont : ContinuousOn ρ (Icc (γ (i-k)) (γ (i+k))))
    (hUpper : ∀ x ∈ Icc (γ (i-k)) (γ (i+k)), ρ x ≤ C)
    (hRep : μ.restrict (Icc (γ (i-k)) (γ (i+k))) =
      (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Icc (γ (i-k)) (γ (i+k)))) :
    let E := γ i
    let L := E-γ (i-k)
    let R := γ (i+k)-E
    (∫ x in E-L..E, ρ x) = (k:ℝ)/N ∧ (∫ x in E..E+R, ρ x) = (k:ℝ)/N ∧
      (k:ℝ)/(N*C) ≤ L ∧ (k:ℝ)/(N*C) ≤ R := by
  intro E L R
  have hi₁ : i-k ≤ i := by omega
  have hi₂ : i ≤ i+k := by omega
  have h₁ : γ (i-k) ≤ γ i := hγ hi₁
  have h₂ : γ i ≤ γ (i+k) := hγ hi₂
  have hS₁ : Icc (γ (i-k)) (γ i) ⊆ Icc (γ (i-k)) (γ (i+k)) := Icc_subset_Icc_right h₂
  have hS₂ : Icc (γ i) (γ (i+k)) ⊆ Icc (γ (i-k)) (γ (i+k)) := Icc_subset_Icc_left h₁
  have hRep₁ := restrict_eq_of_restrict_eq_on_subset hRep measurableSet_Ioc (Ioc_subset_Icc_self.trans hS₁)
  have hRep₂ := restrict_eq_of_restrict_eq_on_subset hRep measurableSet_Ioc (Ioc_subset_Icc_self.trans hS₂)
  have hM₁ := intervalIntegral_density_eq_quantile_rank_difference hγ hi₁ hLo hMid hρ hρPos hRep₁
  have hM₂ := intervalIntegral_density_eq_quantile_rank_difference hγ hi₂ hMid hHi hρ hρPos hRep₂
  rw [show i-(i-k) = k by omega] at hM₁
  rw [show i+k-i = k by omega] at hM₂
  have hU₁ := (intervalIntegral_shortRangeDensity_bounds h₁ (hCont.mono hS₁)
    (fun x _ => hρPos x) (fun x hx => hUpper x (hS₁ hx))).2
  have hU₂ := (intervalIntegral_shortRangeDensity_bounds h₂ (hCont.mono hS₂)
    (fun x _ => hρPos x) (fun x hx => hUpper x (hS₂ hx))).2
  rw [hM₁] at hU₁
  rw [hM₂] at hU₂
  have hL : (k:ℝ)/(N*C) ≤ L := by
    rw [← div_div]
    exact (div_le_iff₀ hC).2 (by simpa only [L,E,mul_comm] using hU₁)
  have hR : (k:ℝ)/(N*C) ≤ R := by
    rw [← div_div]
    exact (div_le_iff₀ hC).2 (by simpa only [R,E,mul_comm] using hU₂)
  have hEL : E-L = γ (i-k) := by dsimp [E,L]; ring
  have hER : E+R = γ (i+k) := by dsimp [E,R]; ring
  rw [hEL,hER]
  exact ⟨hM₁,hM₂,hL,hR⟩

/-- A small rigidity displacement preserves half the two quantile separations
at the empirical observation energy. -/
theorem shortRange_empirical_cutoff_radii_of_quantile {γL γR E E' L : ℝ}
    (hL : 2*L ≤ E'-γL) (hR : 2*L ≤ γR-E') (hMove : |E-E'| ≤ L) :
    γL ≤ E-L ∧ E+L ≤ γR := by
  rw [abs_le] at hMove
  exact ⟨by linarith only [hL,hMove.1],by linarith only [hR,hMove.2]⟩

end LevyProbe
