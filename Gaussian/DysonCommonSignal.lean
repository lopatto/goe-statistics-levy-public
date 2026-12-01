module

public import Gaussian.DysonOUGenerator

/-! Deterministic cancellation and contraction for the same-signal Dyson equations. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval NNReal

namespace LevyProbe

/-- The symmetric rate of the difference equation in LSY (2.38). -/
def dysonComparisonRate {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * ((x i - x j) * (y i - y j))⁻¹

theorem dysonComparisonRate_comm {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    dysonComparisonRate x y i j = dysonComparisonRate x y j i := by
  unfold dysonComparisonRate
  rw [show (x i - x j) * (y i - y j) = (x j - x i) * (y j - y i) by ring]

theorem dysonComparisonRate_nonneg {n : ℕ} {x y : Fin n → ℝ} (hx : Monotone x) (hy : Monotone y)
    (i j : Fin n) : 0 ≤ dysonComparisonRate x y i j := by
  apply mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
  apply inv_nonneg.2
  rcases le_total i j with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hx h)) (sub_nonpos.2 (hy h))
  · exact mul_nonneg (sub_nonneg.2 (hx h)) (sub_nonneg.2 (hy h))

/-- Subtracting the two reciprocal-gap drifts gives the discrete divergence operator on
their coordinate difference. -/
theorem dysonRepulsion_sub {n : ℕ} {x y : Fin n → ℝ} (hx : Function.Injective x)
    (hy : Function.Injective y) (i : Fin n) :
    dysonRepulsion x i - dysonRepulsion y i =
      ∑ j, dysonComparisonRate x y i j * ((x j - y j) - (x i - y i)) := by
  classical
  unfold dysonRepulsion
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    sub_self (x i - y i), mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij := (Finset.ne_of_mem_erase hj).symm
  have hX : x i - x j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hx h))
  have hY : y i - y j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hy h))
  rw [dysonComparisonRate, mul_assoc]
  congr 1
  field_simp
  ring

/-- The energy of a difference evolving by a symmetric discrete divergence operator dissipates
at the sum of squared differences weighted by the rates. -/
private theorem symmetric_difference_energy {n : ℕ} (b : Fin n → Fin n → ℝ)
    (hb : ∀ i j, b i j = b j i) (d : Fin n → ℝ) :
    (∑ i, 2 * d i * ∑ j, b i j * (d j - d i)) = -(∑ i, ∑ j, b i j * (d i - d j)^2) := by
  let A (i j : Fin n) := d i * (b i j * (d j - d i))
  have hswap : (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j := Finset.sum_comm
  calc
    _ = (∑ i, ∑ j, A i j) + (∑ i, ∑ j, A j i) := by
      rw [hswap, ← two_mul]
      simp only [Finset.mul_sum, A, mul_assoc]
    _ = _ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [A]
      rw [← hb i j]
      ring

private theorem continuousOn_dysonRepulsion {n : ℕ} {S : Set ℝ} {x : ℝ → Fin n → ℝ}
    (hcont : ContinuousOn x S) (hx : ∀ t ∈ S, Function.Injective (x t)) (i : Fin n) :
    ContinuousOn (fun t => dysonRepulsion (x t) i) S := by
  apply ContinuousOn.const_mul _ _
  refine continuousOn_finsetSum _ fun j hj => ?_
  have hi : ContinuousOn (fun t => x t i) S := (continuous_apply i).comp_continuousOn hcont
  have hj' : ContinuousOn (fun t => x t j) S := (continuous_apply j).comp_continuousOn hcont
  exact (hi.sub hj').inv₀ fun t ht =>
    sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj).symm (hx t ht h))

/-- A deterministic integral solution with an additive driving signal, on a closed time interval
where the ordered eigenvalues stay distinct. -/
structure DysonPathOn {n : ℕ} (T : ℝ) (B x : ℝ → Fin n → ℝ) : Prop where
  continuousOn : ContinuousOn x (Icc 0 T)
  strictMono : ∀ t ∈ Icc 0 T, StrictMono (x t)
  integral_eq : ∀ t ∈ Icc 0 T, ∀ i, x t i =
    x 0 i + B t i + ∫ v in 0..t, dysonRepulsion (x v) i

/-- The common driving signal cancels from the difference, which is differentiable on
the interior of every interval of distinct spectra. -/
theorem DysonPathOn.hasDerivAt_sub {n : ℕ} {T : ℝ} {B x y : ℝ → Fin n → ℝ}
    (hx : DysonPathOn T B x) (hy : DysonPathOn T B y) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (i : Fin n) :
    HasDerivAt (fun v => x v i - y v i)
      (∑ j, dysonComparisonRate (x t) (y t) i j *
        ((x t j - y t j) - (x t i - y t i))) t := by
  have hN := Icc_mem_nhds ht.1 ht.2
  have hX := continuousOn_dysonRepulsion hx.continuousOn (fun t ht => (hx.strictMono t ht).injective) i
  have hY := continuousOn_dysonRepulsion hy.continuousOn (fun t ht => (hy.strictMono t ht).injective) i
  have hCX := (hX t (Ioo_subset_Icc_self ht)).continuousAt hN
  have hCY := (hY t (Ioo_subset_Icc_self ht)).continuousAt hN
  have hS : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
  have hIX := (hX.mono hS).intervalIntegrable_of_Icc (μ := volume) ht.1.le
  have hIY := (hY.mono hS).intervalIntegrable_of_Icc (μ := volume) ht.1.le
  have hMX := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
    (hX.mono Ioo_subset_Icc_self) t ht
  have hMY := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
    (hY.mono Ioo_subset_Icc_self) t ht
  have hDX := intervalIntegral.integral_hasDerivAt_right hIX hMX hCX
  have hDY := intervalIntegral.integral_hasDerivAt_right hIY hMY hCY
  have hSame : (fun u => x 0 i - y 0 i +
      ((∫ v in 0..u, dysonRepulsion (x v) i) - ∫ v in 0..u, dysonRepulsion (y v) i)) =ᶠ[𝓝 t]
        (fun u => x u i - y u i) := by
    filter_upwards [hN] with u hu
    rw [hx.integral_eq u hu i, hy.integral_eq u hu i]
    ring
  rw [← dysonRepulsion_sub (hx.strictMono t (Ioo_subset_Icc_self ht)).injective
    (hy.strictMono t (Ioo_subset_Icc_self ht)).injective i]
  exact hSame.hasDerivAt_iff.mp ((hDX.fun_sub hDY).const_add (x 0 i - y 0 i))

/-- Same-signal Dyson paths contract in squared Euclidean distance on each collision-free
interval. -/
theorem DysonPathOn.antitoneOn_difference_energy {n : ℕ} {T : ℝ} {B x y : ℝ → Fin n → ℝ}
    (hx : DysonPathOn T B x) (hy : DysonPathOn T B y) :
    AntitoneOn (fun t => ∑ i, (x t i - y t i)^2) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => ∑ i, (x t i - y t i)^2) (Icc 0 T) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (((continuous_apply i).comp_continuousOn hx.continuousOn).sub
      ((continuous_apply i).comp_continuousOn hy.continuousOn)).pow 2
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (fun v => ∑ i, (x v i - y v i)^2)
      (-(∑ i, ∑ j, dysonComparisonRate (x t) (y t) i j * ((x t i - y t i) - (x t j - y t j))^2)) t := by
    rw [← symmetric_difference_energy (dysonComparisonRate (x t) (y t)) (dysonComparisonRate_comm _ _)]
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one] using (hx.hasDerivAt_sub hy ht i).fun_pow 2
  refine antitoneOn_of_deriv_nonpos (convex_Icc ..) hc (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    rw [(hd t ht).deriv, neg_nonpos]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
    exact dysonComparisonRate_nonneg (hx.strictMono t (Ioo_subset_Icc_self ht)).monotone
      (hy.strictMono t (Ioo_subset_Icc_self ht)).monotone i j

/-- Two such solutions with the same initial data agree for every time in their common interval. -/
theorem DysonPathOn.eqOn_of_initial_eq {n : ℕ} {T : ℝ} {B x y : ℝ → Fin n → ℝ}
    (hx : DysonPathOn T B x) (hy : DysonPathOn T B y) (h0 : x 0 = y 0) :
    EqOn x y (Icc 0 T) := by
  intro t ht
  funext i
  have hb := hx.antitoneOn_difference_energy hy
    (show 0 ∈ Icc 0 T from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  have hz : (x t i - y t i)^2 ≤ 0 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (x t j - y t j)) (Finset.mem_univ i)).trans
      (by simpa [h0] using hb)
  exact sub_eq_zero.mp (by nlinarith)


/-- If two signals agree through a shorter horizon, their solutions from the same start
agree through that horizon. -/
theorem DysonPathOn.eqOn_of_eqOn_signal {n : ℕ} {T t : ℝ} {B C x y : ℝ → Fin n → ℝ}
    (hx : DysonPathOn T B x) (hy : DysonPathOn T C y) (ht : t ≤ T)
    (hBC : EqOn B C (Icc 0 t)) (hInit : x 0 = y 0) : EqOn x y (Icc 0 t) := by
  have hI : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht
  have hx' : DysonPathOn t B x :=
    ⟨hx.continuousOn.mono hI, fun u hu => hx.strictMono u (hI hu), fun u hu => hx.integral_eq u (hI hu)⟩
  have hy' : DysonPathOn t B y := by
    refine ⟨hy.continuousOn.mono hI, fun u hu => hy.strictMono u (hI hu), ?_⟩
    intro u hu i
    rw [hBC hu]
    exact hy.integral_eq u (hI hu) i
  exact hx'.eqOn_of_initial_eq hy' hInit


private theorem DysonPathOn.continuousOn_repulsion {n : ℕ} {T : ℝ} {B x : ℝ → Fin n → ℝ}
    (hx : DysonPathOn T B x) : ContinuousOn (fun t => dysonRepulsion (x t)) (Icc 0 T) :=
  continuousOn_pi.2 fun i =>
    continuousOn_dysonRepulsion hx.continuousOn (fun t ht => (hx.strictMono t ht).injective) i

/-- The coordinate integral equations hold as one finite-dimensional vector equation. -/
theorem DysonPathOn.vector_integral_eq {n : ℕ} {T : ℝ} {B x : ℝ → Fin n → ℝ}
    (hx : DysonPathOn T B x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t = x 0 + B t + ∫ v in 0..t, dysonRepulsion (x v) := by
  have hInt := (hx.continuousOn_repulsion.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  funext i
  have hProj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm hInt
  change (∫ v in 0..t, dysonRepulsion (x v) i) = (∫ v in 0..t, dysonRepulsion (x v)) i at hProj
  simp only [Pi.add_apply, ← hProj]
  exact hx.integral_eq t ht i

/-- For a time horizon at most half the inverse Lipschitz constant of the drift, the solution
distance in the supremum norm is at most twice the initial and signal errors. -/
theorem DysonPathOn.norm_sub_le_of_small_time {n : ℕ} {T δ : ℝ} {B C x y : ℝ → Fin n → ℝ}
    (hx : DysonPathOn T B x) (hy : DysonPathOn T C y) {S : Set (Fin n → ℝ)} {K : ℝ≥0}
    (hLip : LipschitzOnWith K (fun a : Fin n → ℝ => dysonRepulsion a) S)
    (hXS : MapsTo x (Icc 0 T) S) (hYS : MapsTo y (Icc 0 T) S)
    (hKT : (K : ℝ) * T ≤ 1/2) (hBC : ∀ t ∈ Icc 0 T, ‖B t - C t‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t - y t‖ ≤ 2 * (‖x 0 - y 0‖ + δ) := by
  obtain ⟨u, hu, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩
    ((hx.continuousOn.sub hy.continuousOn).norm)
  let M := ‖x u - y u‖
  have hM (v : ℝ) (hv : v ∈ Icc 0 T) : ‖x v - y v‖ ≤ M := isMaxOn_iff.mp hMax v hv
  have hSX := hx.continuousOn_repulsion.mono (Icc_subset_Icc_right hu.2)
  have hSY := hy.continuousOn_repulsion.mono (Icc_subset_Icc_right hu.2)
  have hIX := hSX.intervalIntegrable_of_Icc (μ := volume) hu.1
  have hIY := hSY.intervalIntegrable_of_Icc (μ := volume) hu.1
  let A := ∫ v in 0..u, dysonRepulsion (x v) - dysonRepulsion (y v)
  have hA : ‖A‖ ≤ ((K : ℝ) * T) * M := by
    have h₁ : ‖A‖ ≤ (K : ℝ) * M * |u - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro v hv
      rw [Set.uIoc_of_le hu.1] at hv
      have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.trans hu.2⟩
      exact (hLip.norm_sub_le (hXS hv') (hYS hv')).trans
        (mul_le_mul_of_nonneg_left (hM v hv') K.coe_nonneg)
    rw [sub_zero, abs_of_nonneg hu.1] at h₁
    calc
      _ ≤ (K : ℝ) * M * u := h₁
      _ ≤ (K : ℝ) * M * T := mul_le_mul_of_nonneg_left hu.2 (mul_nonneg K.coe_nonneg (norm_nonneg _))
      _ = _ := by ring
  have hEq : x u - y u = (x 0 - y 0) + (B u - C u) + A := by
    unfold A
    rw [hx.vector_integral_eq hu, hy.vector_integral_eq hu, intervalIntegral.integral_sub hIX hIY]
    abel
  have hBound : M ≤ ‖x 0 - y 0‖ + δ + ((K : ℝ) * T) * M := calc
    M = ‖(x 0 - y 0) + (B u - C u) + A‖ := congrArg norm hEq
    _ ≤ _ := (norm_add_le ..).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add le_rfl (hBC u hu))) hA)
  exact (hM t ht).trans (by linarith [mul_le_mul_of_nonneg_right hKT (show 0 ≤ M from norm_nonneg _)])

end LevyProbe
