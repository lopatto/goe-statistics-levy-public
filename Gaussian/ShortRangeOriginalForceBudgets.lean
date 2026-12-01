module

public import Gaussian.ShortRangeExteriorForceSize
public import Gaussian.ShortRangeOmittedImaginaryControl
public import Gaussian.ShortRangeContinuedWindowComparison

/-! The local law supplies the two original exterior drift budgets. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace LevyProbe

/-- The original rectangular local law and reference Poisson upper bound
give a logarithmic bound for an exterior row without differentiating its
empirical Stieltjes transform. -/
theorem abs_shortRangeExteriorForcePath_le_of_local_law {n : ℕ} {T : ℝ}
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n))
    {Z : DysonWindowPath n T} (hZ : ∀ t, Function.Injective (Z t))
    (m : C(Icc (0:ℝ) T,ℝ)) (t : Icc (0:ℝ) T) (i : Fin n)
    (μ : Measure ℝ) {h A M R : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hA : 0 ≤ A)
    (hM : |m t| ≤ M) (hSize : R ≤ (n:ℝ)*h)
    (hGap : ∀ j ∈ Finset.univ \ J i, j ≠ i → h ≤ |Z t i-Z t j|)
    (hReg : ∀ y ∈ Icc h 1, (spectralMeasureStieltjes μ ((Z t i:ℂ)+(y:ℂ)*Complex.I)).im ≤ A)
    (hLaw : ∀ y ∈ Icc h 1,
      ‖stieltjesVector (Z t) ((Z t i:ℂ)+(y:ℂ)*Complex.I)-
        spectralMeasureStieltjes μ ((Z t i:ℂ)+(y:ℂ)*Complex.I)‖ ≤ R/((n:ℝ)*y)) :
    |shortRangeExteriorForcePath J ext (n:ℝ) Z m t i| ≤ 4+4*(A+1)+10*(A+1)*Real.log (1/h)+M := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  apply abs_shortRangeExteriorForcePath_le_of_empirical_im J ext hZ m t i hh hh₁ (by positivity) hM hGap
  intro y hy
  have hN : 0 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  have hY := hh.trans_le hy.1
  have hR : R ≤ (Fintype.card (Fin n):ℝ)*y := by
    rw [Fintype.card_fin]
    exact hSize.trans (mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg n))
  exact stieltjesVector_im_le_of_reference_local_law (Z t) μ (Z t i) hN hY hR
    (by simpa only [Fintype.card_fin] using hLaw y hy) (hReg y hy)

/-- An inverse-polynomial lower cutoff converts the exterior logarithm
to exactly the order used in LSY (3.75). -/
theorem shortRange_exterior_log_budget {N A B h d M : ℝ}
    (hN : 2 ≤ N) (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 < h)
    (hCutoff : N^(-d) ≤ h) (hM : M ≤ B*Real.log N) :
    4+4*A+10*A*Real.log (1/h)+M ≤ ((4+4*A)/Real.log 2+10*A*d+B)*Real.log N := by
  have hn := (by norm_num : (0:ℝ) < 2).trans_le hN
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN := Real.log_le_log (by norm_num : (0:ℝ) < 2) hN
  have hExp : Real.log (1/h) ≤ d*Real.log N := by
    rw [one_div,Real.log_inv]
    have hc := Real.log_le_log (Real.rpow_pos_of_pos hn _) hCutoff
    rw [Real.log_rpow hn,neg_mul] at hc
    linarith only [hc]
  have hConstant : 4+4*A ≤ ((4+4*A)/Real.log 2)*Real.log N := by
    calc
      _ = ((4+4*A)/Real.log 2)*Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlN (by positivity)
  have h := add_le_add (add_le_add hConstant (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ 10*A))) hM
  exact h.trans_eq (by ring)

/-- The physical exterior residual is continuous on the closed window.
Consequently all estimates established at positive times extend to the
initial endpoint without a positive-height argument at time zero. -/
theorem norm_shortRangeExteriorForcePath_sub_full_le_of_positiveTime {n : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Fin n → Finset (Fin n)) (ext : Finset (Fin n)) (N : ℝ)
    {Z : DysonWindowPath n T} (hZ : ∀ t, Function.Injective (Z t)) (m : C(Icc (0:ℝ) T,ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ t : Icc (0:ℝ) T, 0 < t.val → ∀ i : Fin n, i ∉ ext →
      |N⁻¹*∑ j ∈ Finset.univ \ J i, (Z t i-Z t j)⁻¹+m t| ≤ C) :
    ‖shortRangeExteriorForcePath J ext N Z m-shortRangeExteriorForcePath J Finset.univ N Z m‖ ≤ C := by
  let F := shortRangeExteriorForcePath J ext N Z m-shortRangeExteriorForcePath J Finset.univ N Z m
  have hAt (i : Fin n) (u : ℝ) (hu : u ∈ Ioc (0:ℝ) T) :
      |extendDysonWindowPath hT.le F u i| ≤ C := by
    let t : Icc (0:ℝ) T := ⟨u,Ioc_subset_Icc_self hu⟩
    rw [extendDysonWindowPath_of_mem hT.le F t.property]
    change |(shortRangeExteriorForcePath J ext N Z m-shortRangeExteriorForcePath J Finset.univ N Z m) t i| ≤ C
    rw [shortRangeExteriorForcePath_sub_full]
    by_cases hi : i ∈ ext
    · simpa [hi] using hC
    · rw [ite_eq_right hi,abs_neg,shortRangeExteriorForcePath_eval_of_simple J Finset.univ N hZ m,
        ite_eq_left (Finset.mem_univ i)]
      exact hBound t hu.1 i hi
  apply (ContinuousMap.norm_le _ hC).2
  intro t
  apply (pi_norm_le_iff_of_nonneg hC).2
  intro i
  let s := {u : ℝ | |extendDysonWindowPath hT.le F u i| ≤ C}
  have hClosed : IsClosed s := isClosed_le
    (((continuous_apply i).comp (continuous_extendDysonWindowPath hT.le F)).abs) continuous_const
  have hSubset := closure_mono (show Ioc (0:ℝ) T ⊆ s from fun u hu => hAt i u hu)
  rw [closure_Ioc hT.ne,hClosed.closure_eq] at hSubset
  have hs := hSubset t.property
  change |extendDysonWindowPath hT.le F t.val i| ≤ C at hs
  rw [extendDysonWindowPath_of_mem hT.le F t.property] at hs
  exact hs

end LevyProbe
