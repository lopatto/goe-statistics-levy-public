module

public import Gaussian.DysonPaddedNormalization
public import Gaussian.ShortRangeMaskedLipschitz
public import Gaussian.ShortRangeReciprocalPathDerivative

/-! Appendix C: the same-signal perturbation by the cross-block repulsion.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace LevyProbe

/-- Keep interactions precisely within each part of the partition. -/
def dysonSeparatedBlockNeighbors {m : ℕ} (native : Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  (Finset.univ.erase i).filter (fun j => (j ∈ native) ↔ (i ∈ native))

theorem dysonSeparatedBlockNeighbors_symm {m : ℕ} (native : Finset (Fin m)) (i j : Fin m) :
    j ∈ dysonSeparatedBlockNeighbors native i ↔ i ∈ dysonSeparatedBlockNeighbors native j := by
  simp only [dysonSeparatedBlockNeighbors,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true]
  exact and_congr ne_comm ⟨Iff.symm,Iff.symm⟩

/-- A lower bound for the gaps in the chosen mask bounds the whole force vector. -/
theorem norm_shortRangeMaskedDysonRepulsion_le_of_gap {m : ℕ}
    (J : Fin m → Finset (Fin m)) {N gap : ℝ} (hN : 0 ≤ N) (hGap : 0 < gap)
    {z : Fin m → ℝ} (hSep : ∀ i j, j ∈ J i → j ≠ i → gap ≤ |z i-z j|) :
    ‖shortRangeMaskedDysonRepulsion J N z‖ ≤ ((m:ℝ)/N)*gap⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have hInv (j : Fin m) (hj : j ∈ J i) : |(z i-z j)⁻¹| ≤ gap⁻¹ := by
    by_cases hji : j = i
    · subst j
      simp only [sub_self,inv_zero,abs_zero]
      positivity
    · rw [abs_inv]
      exact inv_anti₀ hGap (hSep i j hj hji)
  have hSum : |∑ j ∈ J i, (z i-z j)⁻¹| ≤ (m:ℝ)*gap⁻¹ := calc
    _ ≤ ∑ j ∈ J i, |(z i-z j)⁻¹| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ J i, gap⁻¹ := Finset.sum_le_sum hInv
    _ = ((J i).card:ℝ)*gap⁻¹ := by simp
    _ ≤ (m:ℝ)*gap⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hGap.le)
      exact_mod_cast (show (J i).card ≤ m by simpa only [Fintype.card_fin] using Finset.card_le_univ (J i))
  rw [Real.norm_eq_abs,shortRangeMaskedDysonRepulsion,abs_mul,abs_of_nonneg (inv_nonneg.2 hN)]
  exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.2 hN)).trans_eq (by rw [div_eq_mul_inv]; ring)

/-- The full mask with the padding normalization coincides with the native-normalized
reciprocal force. Its diagonal self term is zero. -/
theorem shortRangeMaskedDysonRepulsion_full_eq_native {m : ℕ} (N : ℝ) (z : Fin m → ℝ) :
    shortRangeMaskedDysonRepulsion (fun _ => Finset.univ) N z = dysonNativeNormalizedRepulsion N z := by
  funext i
  unfold shortRangeMaskedDysonRepulsion dysonNativeNormalizedRepulsion
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_self,inv_zero,add_zero]

/-- The omitted mask force is precisely the discrepancy between the
full and block drifts. -/
theorem shortRangeMaskedDysonRepulsion_full_eq_add {m : ℕ}
    (J : Fin m → Finset (Fin m)) (N : ℝ) (z : Fin m → ℝ) :
    shortRangeMaskedDysonRepulsion (fun _ => Finset.univ) N z =
      shortRangeMaskedDysonRepulsion J N z + shortRangeMaskedDysonRepulsion (fun i => Finset.univ \ J i) N z := by
  funext i
  unfold shortRangeMaskedDysonRepulsion
  rw [Pi.add_apply,← mul_add,add_comm (∑ _ ∈ J i,_),Finset.sum_sdiff (Finset.subset_univ (J i))]

/-- An ordered same-noise block solution stays at most
`T * (m/N) / gap` away from the full padded solution. Only separation on the
block solution is used for the cross-block gap. This gives (C.11)–(C.15). -/
theorem norm_dysonPaddedWindow_sub_block_le {m : ℕ} {T N gap : ℝ}
    (hT : 0 ≤ T) (hN : 0 ≤ N) (hGap : 0 < gap) (J : Fin m → Finset (Fin m))
    {d : Fin m → ℝ} {B X Y : DysonWindowPath m T}
    (hX : AdditiveDriftWindowSolves hT (dysonNativeNormalizedRepulsion N) d B X)
    (hY : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N) d B Y)
    (hsX : ∀ t, StrictMono (X t)) (hsY : ∀ t, StrictMono (Y t))
    (hSep : ∀ t i j, j ∈ Finset.univ \ J i → j ≠ i → gap ≤ |Y t i-Y t j|) :
    ‖X-Y‖ ≤ T*(((m:ℝ)/N)*gap⁻¹) := by
  let full (_ : Fin m) : Finset (Fin m) := Finset.univ
  let omitted (i : Fin m) := Finset.univ \ J i
  let F := shortRangeMaskedRepulsionPath omitted N Y
  let G := shortRangeMaskedRepulsionPath J N Y
  let Y' := extendDysonWindowPath hT Y
  have hYInj (t : Icc (0:ℝ) T) : Function.Injective (Y t) := (hsY t).injective
  have hZero : dysonWindowSignalPrimitive (n:=m) hT 0 = 0 := by
    apply ContinuousMap.ext
    intro t
    change (∫ _ in (0:ℝ)..t.val, (0 : Fin m → ℝ)) = 0
    exact intervalIntegral.integral_zero
  have hFull (z : Fin m → ℝ) : shortRangeMaskedDysonRepulsion full N z = dysonNativeNormalizedRepulsion N z :=
    shortRangeMaskedDysonRepulsion_full_eq_native N z
  have hXFull : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion full N) d
      (B+dysonWindowSignalPrimitive hT 0) X := by
    intro t
    simp only [hZero,add_zero,hFull]
    exact hX t
  have hEqF (v : ℝ) : extendDysonWindowPath hT F v = shortRangeMaskedDysonRepulsion omitted N (Y' v) :=
    shortRangeMaskedRepulsionPath_eval_of_simple omitted N hYInj (projIcc 0 T hT v)
  have hEqG (v : ℝ) : extendDysonWindowPath hT G v = shortRangeMaskedDysonRepulsion J N (Y' v) :=
    shortRangeMaskedRepulsionPath_eval_of_simple J N hYInj (projIcc 0 T hT v)
  have hYFull : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion full N) d
      (B+dysonWindowSignalPrimitive hT (-F)) Y := by
    intro t
    have hDrift : (∫ v in (0:ℝ)..t.val, shortRangeMaskedDysonRepulsion full N (Y' v)) =
        (∫ v in (0:ℝ)..t.val, shortRangeMaskedDysonRepulsion J N (Y' v)) +
          ∫ v in (0:ℝ)..t.val, extendDysonWindowPath hT F v := by
      calc
        _ = ∫ v in (0:ℝ)..t.val, extendDysonWindowPath hT G v+extendDysonWindowPath hT F v := by
          apply intervalIntegral.integral_congr
          intro v _
          change shortRangeMaskedDysonRepulsion full N (Y' v) =
            extendDysonWindowPath hT G v + extendDysonWindowPath hT F v
          rw [hEqG,hEqF]
          exact shortRangeMaskedDysonRepulsion_full_eq_add J N (Y' v)
        _ = _ := by
          rw [intervalIntegral.integral_add ((continuous_extendDysonWindowPath hT G).intervalIntegrable _ _)
            ((continuous_extendDysonWindowPath hT F).intervalIntegrable _ _)]
          congr 1
          exact intervalIntegral.integral_congr fun v _ => hEqG v
    have hs := hY t
    change Y t = d + (B t-B ⟨0,left_mem_Icc.2 hT⟩) +
      ∫ v in (0:ℝ)..t.val, shortRangeMaskedDysonRepulsion J N (Y' v) at hs
    have hP : dysonWindowSignalPrimitive hT (-F) t = -(∫ v in (0:ℝ)..t.val, extendDysonWindowPath hT F v) := by
      change (∫ v in (0:ℝ)..t.val, -extendDysonWindowPath hT F v) = _
      exact intervalIntegral.integral_neg
    rw [hs,hDrift]
    simp only [ContinuousMap.add_apply,dysonWindowSignalPrimitive_zero,add_zero,hP]
    abel
  have hFBound : ‖F‖ ≤ ((m:ℝ)/N)*gap⁻¹ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    rw [show F t = shortRangeMaskedDysonRepulsion omitted N (Y t) from
      shortRangeMaskedRepulsionPath_eval_of_simple omitted N hYInj t]
    exact norm_shortRangeMaskedDysonRepulsion_le_of_gap omitted hN hGap (hSep t)
  have hSub := hXFull.norm_sub_le_initial_add_forcing hT full (fun _ _ => by simp [full]) hN hYFull hsX hsY
  simp only [sub_self,norm_zero,zero_add,sub_neg_eq_add] at hSub
  exact hSub.trans (mul_le_mul_of_nonneg_left hFBound hT)

end LevyProbe
