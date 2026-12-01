module

public import Gaussian.GOEFourierCentralLabels
public import Gaussian.FactorialCouplingObservedBandExpectation
public import Gaussian.ShortRangeDuhamelPowerScales

/-! The canonical Fourier band and the native observed band agree on the supported labels. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace LevyProbe

/-- The canonical Fourier tuple set is the observed factorial band for
the index convention used in GOE Fourier translation. -/
theorem goeCentralLabelTuples_eq_orderedFactorialBand (n k width : ℕ) :
    goeCentralLabelTuples n k width =
      orderedFactorialBand (k+1) (Finset.univ.filter
        (fun j : Fin n => n/2 ≤ j.val+width ∧ j.val ≤ n/2+width)) := by
  classical
  ext j
  simp only [goeCentralLabelTuples,orderedFactorialBand,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The exact native median band of smaller width lies in both large
observed bands. One extra rank accounts for the even-dimension center
difference between their two index conventions. -/
theorem lsy_inner_native_band_subset_observed_and_fourier
    {n small width : ℕ} {l u lo hi : Fin (n+1)}
    (hL : (l:ℝ) = ((n/2:ℕ):ℝ)-(small:ℝ)) (hU : (u:ℝ) = ((n/2:ℕ):ℝ)+(small:ℝ))
    (hLo : (lo:ℝ) = ((n/2:ℕ):ℝ)-(width:ℝ)) (hHi : (hi:ℝ) = ((n/2:ℕ):ℝ)+(width:ℝ))
    (hWidth : small+1 ≤ width) :
    Finset.Icc l u ⊆ Finset.Icc lo hi ∧
    Finset.Icc l u ⊆ Finset.univ.filter (fun j : Fin (n+1) =>
      (n+1)/2 ≤ j.val+width ∧ j.val ≤ (n+1)/2+width) := by
  have hL' : l.val+small = n/2 := by
    exact_mod_cast (show (l:ℝ)+(small:ℝ) = ((n/2:ℕ):ℝ) by linarith only [hL])
  have hU' : u.val = n/2+small := by exact_mod_cast hU
  have hLo' : lo.val+width = n/2 := by
    exact_mod_cast (show (lo:ℝ)+(width:ℝ) = ((n/2:ℕ):ℝ) by linarith only [hLo])
  have hHi' : hi.val = n/2+width := by exact_mod_cast hHi
  constructor
  · intro j hj
    obtain ⟨hLj,hjU⟩ := Finset.mem_Icc.mp hj
    have hLj' : l.val ≤ j.val := hLj
    have hjU' : j.val ≤ u.val := hjU
    apply Finset.mem_Icc.mpr
    change lo.val ≤ j.val ∧ j.val ≤ hi.val
    omega
  · intro j hj
    obtain ⟨hLj,hjU⟩ := Finset.mem_Icc.mp hj
    have hLj' : l.val ≤ j.val := hLj
    have hjU' : j.val ≤ u.val := hjU
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    omega

/-- At every positive rank power, the chosen smaller native support
band eventually leaves at least one rank before the enclosing width. -/
theorem eventually_lsy_floor_half_rank_add_one_le {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, let N := ((n+1:ℕ):ℝ)
      ⌊N^(q/2)⌋₊+1 ≤ ⌊N^q⌋₊ := by
  have hLarge := (tendsto_add_atTop_nat 1).eventually
    (eventually_shortRangeConstant_le_nat_rpow 2 (half_pos hq))
  filter_upwards [hLarge] with n hLarge
  intro N
  have hN : 0 < N := by unfold N; positivity
  have hTwo : 2 ≤ N^(q/2) := hLarge
  apply Nat.le_floor
  rw [Nat.cast_add,Nat.cast_one]
  have hFloor : (⌊N^(q/2)⌋₊:ℝ) ≤ N^(q/2) := Nat.floor_le (Real.rpow_nonneg hN.le _)
  have hSquare : (N^(q/2))^2 = N^q := by
    rw [← Real.rpow_mul_natCast hN.le,show (q/2)*((2:ℕ):ℝ)=q by push_cast; ring]
  have hSmall : N^(q/2)+1 ≤ (N^(q/2))^2 := by nlinarith only [hTwo,sq_nonneg (N^(q/2)-2)]
  exact (add_le_add hFloor le_rfl).trans (hSmall.trans_eq hSquare)

/-- Once a common supported band belongs to both tuple windows, changing
the observation convention costs only the factorial tail of the bad event. -/
theorem norm_integral_orderedFactorialBands_sub_le_of_inner_support
    {n k : ℕ} {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {v : Ω → Fin n → ℝ} (hv : AEMeasurable v μ)
    (small left right : Finset (Fin n)) (hLeft : small ⊆ left) (hRight : small ⊆ right)
    {F : (Fin k → ℝ) → V} (hF : Continuous F) {B S : ℝ} (hB : ∀ z, ‖F z‖ ≤ B)
    (hSupport : ∀ z i, S < |z i| → F z = 0)
    {good : Set Ω} (hGood : MeasurableSet good)
    (hOutside : ∀ᵐ w ∂μ.restrict good, ∀ i ∉ small, S < |v w i|) :
    ‖(∫ w, ∑ j ∈ orderedFactorialBand k left, F (fun i => v w (j i)) ∂μ)-
      (∫ w, ∑ j ∈ orderedFactorialBand k right, F (fun i => v w (j i)) ∂μ)‖ ≤
      4*(n:ℝ)^k*B*μ.real goodᶜ := by
  let full (w : Ω) := ∑ j : Fin k ↪ Fin n, F (fun i => v w (j i))
  let band (A : Finset (Fin n)) (w : Ω) := ∑ j ∈ orderedFactorialBand k A, F (fun i => v w (j i))
  have hStep (A : Finset (Fin n)) (hA : small ⊆ A) :
      ‖(∫ w, full w ∂μ)-(∫ w, band A w ∂μ)‖ ≤ 2*(n:ℝ)^k*B*μ.real goodᶜ := by
    have hEq : ∀ᵐ w ∂μ.restrict good, ‖full w-band A w‖ ≤ (0:ℝ) := hOutside.mono fun w hw => by
      have he := sum_orderedFactorialSum_eq_band_of_outside A (v w) hSupport
        (fun i hi => hw i (fun h => hi (hA h)))
      change full w = band A w at he
      rw [he,sub_self,norm_zero]
    have h := norm_integral_orderedFactorialSum_sub_band_le_of_ae_good_bound (x := v) (y := v)
      μ hv hv A hF hB le_rfl hGood hEq
    exact h.trans_eq (by ring)
  change ‖(∫ w, band left w ∂μ)-(∫ w, band right w ∂μ)‖ ≤ _
  have hTriangle := dist_triangle (∫ w, band left w ∂μ) (∫ w, full w ∂μ) (∫ w, band right w ∂μ)
  simp only [dist_eq_norm] at hTriangle
  rw [norm_sub_rev (∫ w, band left w ∂μ) (∫ w, full w ∂μ)] at hTriangle
  exact hTriangle.trans ((add_le_add (hStep left hLeft) (hStep right hRight)).trans_eq (by ring))

end LevyProbe
