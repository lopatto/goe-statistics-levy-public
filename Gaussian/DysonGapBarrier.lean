module

public import Gaussian.DysonGapComparisonData
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Finite-dimensional gap comparison for collision-free paths driven by the same signal. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace LevyProbe

/-- A finite continuous family that starts strictly positive cannot cross zero while each
vanishing coordinate has a strictly inward derivative. -/
private theorem positiveOn_of_inward_derivative {ι : Type*} [Finite ι]
    {T : ℝ} {f : ι → ℝ → ℝ} (hC : ∀ i, ContinuousOn (f i) (Icc 0 T))
    (h₀ : ∀ i, 0 < f i 0)
    (hD : ∀ t ∈ Ioo 0 T, ∀ i, f i t = 0 → (∀ j, 0 ≤ f j t) →
      ∃ d > 0, HasDerivAt (f i) d t) :
    ∀ t ∈ Ico 0 T, ∀ i, 0 < f i t := by
  intro t ht i
  by_contra! hBad
  let J := Icc (0:ℝ) t
  let K : Set J := ⋃ j, {u | f j u.val ≤ 0}
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j =>
    isClosed_le (continuousOn_iff_continuous_domRestrict.1 ((hC j).mono (Icc_subset_Icc_right ht.2.le)))
      continuous_const
  have hN : K.Nonempty := ⟨⟨t,ht.1,le_rfl⟩, mem_iUnion.2 ⟨i,hBad⟩⟩
  obtain ⟨u,hu,hmin⟩ := hK.isCompact.exists_isMinOn hN continuous_subtype_val.continuousOn
  obtain ⟨j,hj⟩ := mem_iUnion.1 hu
  change f j u.val ≤ 0 at hj
  have hu₀ : 0 < u.val := lt_of_le_of_ne u.property.1 (fun h => (not_le_of_gt (h₀ j)) (h ▸ hj))
  have hPos (v : ℝ) (hv : v ∈ Ioo 0 u.val) (j : ι) : 0 < f j v := by
    by_contra! hz
    let z : J := ⟨v,hv.1.le,hv.2.le.trans u.property.2⟩
    have hzK : z ∈ K := mem_iUnion.2 ⟨j,hz⟩
    exact (not_le_of_gt hv.2) (hmin hzK)
  have hSub : Ioo 0 u.val ⊆ Icc 0 T := fun v hv =>
    ⟨hv.1.le, hv.2.le.trans (u.property.2.trans ht.2.le)⟩
  have hNonneg (j : ι) : 0 ≤ f j u.val := by
    have hCB : ContinuousWithinAt (f j) (Ioo 0 u.val) u.val :=
      ((hC j) u.val ⟨hu₀.le,u.property.2.trans ht.2.le⟩).mono hSub
    have : (𝓝[Ioo 0 u.val] u.val).NeBot := right_nhdsWithin_Ioo_neBot hu₀
    exact ge_of_tendsto hCB (mem_of_superset self_mem_nhdsWithin fun v hv => (hPos v hv j).le)
  have hEq : f j u.val = 0 := le_antisymm hj (hNonneg j)
  obtain ⟨d,hd,hdf⟩ := hD u.val ⟨hu₀,u.property.2.trans_lt ht.2⟩ j hEq hNonneg
  have : (𝓝[Ioo 0 u.val] u.val).NeBot := right_nhdsWithin_Ioo_neBot hu₀
  have hS := (hdf.neg.hasDerivWithinAt (s:=Ioo 0 u.val)).limsup_slope_le'
    (fun hv => lt_irrefl _ hv.2) (neg_neg_of_pos hd)
  obtain ⟨v,hvSlope,hv⟩ := (hS.and self_mem_nhdsWithin).exists
  rw [slope_def_field] at hvSlope
  change (-f j v - -f j u.val) / (v-u.val) < 0 at hvSlope
  rw [hEq,neg_zero,sub_zero] at hvSlope
  exact (not_lt_of_ge (div_nonneg_of_nonpos (neg_nonpos.2 (hPos v hv j).le)
    (sub_nonpos.2 hv.2.le))) hvSlope

private theorem dysonDifferenceGenerator_add_scaled {n : ℕ} (x y u v : Fin n → ℝ)
    (a : ℝ) (j : Fin n) :
    dysonDifferenceGenerator x y (u+a • v) j =
      dysonDifferenceGenerator x y u j + a * dysonDifferenceGenerator x y v j := by
  unfold dysonDifferenceGenerator
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change dysonComparisonRate x y j k * ((u k+a*v k)-(u j+a*v j)) = _
  ring

/-- With a common additive driving signal, an initial ordering of all adjacent gaps is
preserved on the collision-free interval. -/
theorem DysonPathOn.adjacentGap_le_of_initial {n : ℕ} {T : ℝ} {B x y : ℝ → Fin (n+1) → ℝ}
    (hx : DysonPathOn T B x) (hy : DysonPathOn T B y)
    (hinit : ∀ i, dysonAdjacentGap (y 0) i ≤ dysonAdjacentGap (x 0) i)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin n) :
    dysonAdjacentGap (y t) i ≤ dysonAdjacentGap (x t) i := by
  let I := Icc (0:ℝ) T
  let u (v : ℝ) := x v - y v
  let r (j : Fin (n+1)) : ℝ := j.val
  let A (v : ℝ) := dysonDifferenceGenerator (x v) (y v)
  have hA (j : Fin (n+1)) : ContinuousOn (fun v => A v r j) I := by
    unfold A dysonDifferenceGenerator
    refine continuousOn_finsetSum _ fun k _ => ?_
    apply ContinuousOn.mul_const
    by_cases e : j = k
    · subst k
      simpa only [dysonComparisonRate,sub_self,mul_zero,inv_zero] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) I)
    · unfold dysonComparisonRate
      have hX := ((continuous_apply j).comp_continuousOn hx.continuousOn).sub
        ((continuous_apply k).comp_continuousOn hx.continuousOn)
      have hY := ((continuous_apply j).comp_continuousOn hy.continuousOn).sub
        ((continuous_apply k).comp_continuousOn hy.continuousOn)
      refine ((hX.mul hY).inv₀ fun v hv => mul_ne_zero ?_ ?_).const_mul _
      · exact sub_ne_zero.2 fun he => e ((hx.strictMono v hv).injective he)
      · exact sub_ne_zero.2 fun he => e ((hy.strictMono v hv).injective he)
  let M (j : Fin n) := sSup ((fun v => dysonAdjacentGap (A v r) j) '' I)
  let L := 1 + ∑ j : Fin n, |M j|
  have hBound (v : ℝ) (hv : v ∈ I) (j : Fin n) : dysonAdjacentGap (A v r) j < L := by
    have hComp : IsCompact ((fun v => dysonAdjacentGap (A v r) j) '' I) :=
      isCompact_Icc.image_of_continuousOn ((hA j.succ).sub (hA j.castSucc))
    have hm := le_csSup hComp.bddAbove (mem_image_of_mem _ hv)
    have hSum := Finset.single_le_sum (f:=fun k : Fin n => |M k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    exact lt_of_le_of_lt (hm.trans ((le_abs_self _).trans hSum)) (by unfold L; linarith)
  have hr (j : Fin n) : dysonAdjacentGap r j = 1 := by
    simp only [r,dysonAdjacentGap,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    ring
  have hDeriv (v : ℝ) (hv : v ∈ Ioo 0 T) (j : Fin (n+1)) :
      HasDerivAt (fun t => u t j) (A v (u v) j) v := hx.hasDerivAt_sub hy hv j
  have hCont (j : Fin n) : ContinuousOn (fun v => dysonAdjacentGap (u v) j) I :=
    ((continuous_apply j.succ).comp_continuousOn (hx.continuousOn.sub hy.continuousOn)).sub
      ((continuous_apply j.castSucc).comp_continuousOn (hx.continuousOn.sub hy.continuousOn))
  have hZero (j : Fin n) : 0 ≤ dysonAdjacentGap (u 0) j := by
    change 0 ≤ (x 0 j.succ-y 0 j.succ)-(x 0 j.castSucc-y 0 j.castSucc)
    have hh := hinit j
    unfold dysonAdjacentGap at hh
    linarith
  have hPerturb (ε : ℝ) (hε : 0 < ε) (v : ℝ) (hv : v ∈ Ico 0 T) :
      0 < dysonAdjacentGap (u v) i + ε*Real.exp (L*v) := by
    let b (w : ℝ) := ε*Real.exp (L*w)
    let F (j : Fin n) (w : ℝ) := dysonAdjacentGap (u w) j + b w
    have hB (w : ℝ) : HasDerivAt b (b w*L) w := by
      have hE := (((hasDerivAt_id w).const_mul L).exp).const_mul ε
      convert hE using 1 <;> simp [b,mul_assoc]
    have hbC : Continuous b := by
      unfold b
      fun_prop
    have hĈ (j : Fin n) : ContinuousOn (F j) I := (hCont j).add hbC.continuousOn
    have hInit (j : Fin n) : 0 < F j 0 := add_pos_of_nonneg_of_pos (hZero j) (mul_pos hε (Real.exp_pos _))
    apply positiveOn_of_inward_derivative hĈ hInit _ v hv i
    intro w hw j hz hPos
    let d := u w + b w • r
    have hGap (k : Fin n) : dysonAdjacentGap d k = F k w := by
      have h := hr k
      change r k.succ-r k.castSucc = 1 at h
      change (u w k.succ+b w*r k.succ)-(u w k.castSucc+b w*r k.castSucc) =
        (u w k.succ-u w k.castSucc)+b w
      linear_combination b w*h
    have hMono : Monotone d := Fin.monotone_iff_le_succ.2 fun k => sub_nonneg.1 (by
      change 0 ≤ dysonAdjacentGap d k
      rw [hGap k]
      exact hPos k)
    have hEq : d j.succ = d j.castSucc := sub_eq_zero.1 (by
      change dysonAdjacentGap d j = 0
      rw [hGap j,hz])
    have hInward := dysonDifferenceGenerator_adjacentGap_nonneg
      (hx.strictMono w (Ioo_subset_Icc_self hw)) (hy.strictMono w (Ioo_subset_Icc_self hw)) hMono j hEq
    have hLin : dysonAdjacentGap (A w d) j = dysonAdjacentGap (A w (u w)) j +
        b w * dysonAdjacentGap (A w r) j := by
      unfold dysonAdjacentGap A d
      rw [dysonDifferenceGenerator_add_scaled,dysonDifferenceGenerator_add_scaled]
      ring
    have hStrict : 0 < dysonAdjacentGap (A w (u w)) j + b w*L := by
      have hc : 0 < b w := mul_pos hε (Real.exp_pos _)
      have he := mul_pos hc (sub_pos.2 (hBound w (Ioo_subset_Icc_self hw) j))
      change 0 ≤ dysonAdjacentGap (A w d) j at hInward
      rw [hLin] at hInward
      nlinarith only [he,hInward]
    exact ⟨_,hStrict,((hDeriv w hw j.succ).sub (hDeriv w hw j.castSucc)).add (hB w)⟩
  have hInterior (v : ℝ) (hv : v ∈ Ico 0 T) : 0 ≤ dysonAdjacentGap (u v) i := by
    by_contra! hh
    let ε := -dysonAdjacentGap (u v) i / (2*Real.exp (L*v))
    have hε : 0 < ε := div_pos (neg_pos.2 hh) (by positivity)
    have hE := hPerturb ε hε v hv
    have he : ε*Real.exp (L*v) = -dysonAdjacentGap (u v) i/2 := by
      unfold ε
      field_simp
    rw [he] at hE
    linarith
  have hFinal : 0 ≤ dysonAdjacentGap (u t) i := by
    by_cases he : t = T
    · subst T
      rcases eq_or_lt_of_le ht.1 with e | h
      · rw [← e]
        exact hZero i
      · have : (𝓝[Ioo 0 t] t).NeBot := right_nhdsWithin_Ioo_neBot h
        exact ge_of_tendsto (((hCont i) t ht).mono Ioo_subset_Icc_self)
          (mem_of_superset self_mem_nhdsWithin fun v hv => hInterior v ⟨hv.1.le,hv.2⟩)
    · exact hInterior t ⟨ht.1,lt_of_le_of_ne ht.2 he⟩
  change 0 ≤ (x t i.succ-y t i.succ)-(x t i.castSucc-y t i.castSucc) at hFinal
  unfold dysonAdjacentGap
  linarith

end LevyProbe
