module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! Differentiating a fixed cumulative rank along a moving parameter. -/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LevyProbe

private theorem exists_derivative_mul_sub_on_interval {f d : ℝ → ℝ} {u v lo hi : ℝ}
    (hu : u ∈ Ioo lo hi) (hv : v ∈ Ioo lo hi)
    (hD : ∀ x ∈ Ioo lo hi, HasDerivAt f (d x) x) :
    ∃ x ∈ uIcc u v, f v-f u = d x*(v-u) := by
  have hForward {a b : ℝ} (ha : a ∈ Ioo lo hi) (hb : b ∈ Ioo lo hi) (hab : a < b) :
      ∃ x ∈ Ioo a b, f b-f a = d x*(b-a) := by
    have hSet : Icc a b ⊆ Ioo lo hi := fun _ hx => ⟨ha.1.trans_le hx.1,hx.2.trans_lt hb.2⟩
    have hC : ContinuousOn f (Icc a b) := fun x hx => (hD x (hSet hx)).continuousAt.continuousWithinAt
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f d hab hC
      (fun y hy => hD y (hSet (Ioo_subset_Icc_self hy)))
    refine ⟨x,hx,?_⟩
    exact ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm
  rcases lt_trichotomy u v with huv | huv | huv
  · obtain ⟨x,hx,he⟩ := hForward hu hv huv
    exact ⟨x,by rw [uIcc_of_le huv.le]; exact Ioo_subset_Icc_self hx,he⟩
  · subst v
    exact ⟨u,left_mem_uIcc,by simp⟩
  · obtain ⟨x,hx,he⟩ := hForward hv hu huv
    refine ⟨x,by rw [uIcc_of_ge huv.le]; exact Ioo_subset_Icc_self hx,?_⟩
    linear_combination -he

/-- A continuous curve on a fixed cumulative level has the usual implicit
derivative if the energy derivative is jointly continuous and nonzero. -/
theorem hasDerivWithinAt_of_parametric_constant_level
    {F d : ℝ → ℝ → ℝ} {E : ℝ → ℝ} {s : Set ℝ} {a lo hi fA : ℝ}
    (ha : E a ∈ Ioo lo hi) (hE : ContinuousWithinAt E s a)
    (hFixed : ∀ b ∈ s, F b (E b) = F a (E a))
    (hA : HasDerivWithinAt (fun b => F b (E a)) fA s a)
    (hD : ∀ b ∈ s, ∀ x ∈ Ioo lo hi, HasDerivAt (F b) (d b x) x)
    (hC : ContinuousWithinAt (fun p : ℝ × ℝ => d p.1 p.2) (s ×ˢ Ioo lo hi) (a,E a))
    (hDen : d a (E a) ≠ 0) :
    HasDerivWithinAt E (-fA/d a (E a)) s a := by
  classical
  let l := 𝓝[s \ {a}] a
  have hLe : l ≤ 𝓝[s] a := nhdsWithin_mono _ sdiff_subset
  have hDome : ∀ᶠ b in l, b ∈ s := by
    exact Filter.mem_of_superset (self_mem_nhdsWithin (s := s \ {a})) fun _ hb => hb.1
  have hE' : Tendsto E l (𝓝 (E a)) := hE.mono_left hLe
  have hEI : ∀ᶠ b in l, E b ∈ Ioo lo hi := hE' (Ioo_mem_nhds ha.1 ha.2)
  let P := fun b x => x ∈ uIcc (E a) (E b) ∧
    F b (E b)-F b (E a) = d b x*(E b-E a)
  let p := fun b =>
    if hp : ∃ x, P b x then Classical.choose hp else E a
  have hP : ∀ᶠ b in l, P b (p b) := by
    filter_upwards [hDome,hEI] with b hb hI
    have hExist : ∃ x, P b x := exists_derivative_mul_sub_on_interval ha hI (hD b hb)
    simpa only [p,dite_eq_left hExist] using Classical.choose_spec hExist
  have hDist : Tendsto (fun b => dist (E b) (E a)) l (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℝ => E a) l (𝓝 (E a)) := tendsto_const_nhds
    simpa only [dist_self] using hE'.dist hConst
  have hpT : Tendsto p l (𝓝 (E a)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hP.mono fun b hb => by
        simpa only [Real.dist_eq] using abs_sub_left_of_mem_uIcc hb.1) hDist
  have hSet : ∀ᶠ b in l, (b,p b) ∈ s ×ˢ Ioo lo hi :=
    hDome.and (hpT (Ioo_mem_nhds ha.1 ha.2))
  have hTP : Tendsto (fun b => (b,p b)) l (𝓝[s ×ˢ Ioo lo hi] (a,E a)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hpT,hSet⟩
  have hK : Tendsto (fun b => d b (p b)) l (𝓝 (d a (E a))) := hC.tendsto.comp hTP
  have hNe : ∀ᶠ b in l, d b (p b) ≠ 0 := hK (IsOpen.mem_nhds isOpen_ne hDen)
  have hQuot : Tendsto (fun b => -(slope (fun b => F b (E a)) a b)/d b (p b))
      l (𝓝 (-fA/d a (E a))) := by
    exact ((hasDerivWithinAt_iff_tendsto_slope.mp hA).neg.div hK hDen).congr'
      (Eventually.of_forall fun _ => rfl)
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply hQuot.congr'
  filter_upwards [hP,hDome,hNe] with b hb hbS hN
  symm
  apply (eq_div_iff hN).mpr
  have hEq := hb.2
  rw [hFixed b hbS] at hEq
  simp only [slope_def_module,smul_eq_mul]
  linear_combination -((b-a)⁻¹)*hEq

end LevyProbe
