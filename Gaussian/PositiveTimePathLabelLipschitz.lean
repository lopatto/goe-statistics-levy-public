module

public import Gaussian.AdditiveDriftWindowPrimitiveDerivative

/-! Uniform positive-time slopes control the label family down to its continuous initial value. -/

@[expose] public section

noncomputable section

open Set Topology
open scoped unitInterval NNReal

namespace LevyProbe

/-- A uniform pointwise bound on positive-time label derivatives gives a label
Lipschitz estimate in the whole compact time-path norm, including the initial time. -/
theorem lipschitzWith_of_positiveTime_pathLabel_derivative_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T)
    {F : I → C(Icc (0:ℝ) T,E)} {d : I → ℝ → E} {L : ℝ≥0}
    (hDeriv : ∀ a : I, ∀ t : Icc (0:ℝ) T, 0 < t.val →
      HasDerivWithinAt (fun b : ℝ => F (projIcc 0 1 zero_le_one b) t) (d a t.val) (Icc 0 1) a.val)
    (hBound : ∀ a : I, ∀ t ∈ Ioc 0 T, ‖d a t‖ ≤ L) : LipschitzWith L F := by
  let q := projIcc (0:ℝ) 1 zero_le_one
  let p := projIcc (0:ℝ) T hT.le
  have hq (a : I) : q a.val = a := projIcc_of_mem _ a.property
  have hp : Continuous p := continuous_projIcc
  apply lipschitzWith_iff_dist_le_mul.2
  intro a b
  rw [dist_comm (F a) (F b),dist_eq_norm,show dist a b = dist a.val b.val from rfl,dist_comm a.val b.val,dist_eq_norm]
  let k := (L:ℝ)*‖b.val-a.val‖
  have hK : 0 ≤ k := by dsimp [k]; positivity
  apply (ContinuousMap.norm_le _ hK).2
  intro t
  let S := {u : ℝ | ‖F b (p u)-F a (p u)‖ ≤ k}
  have hS : IsClosed S :=
    isClosed_le (((F b).continuous.comp hp).sub ((F a).continuous.comp hp)).norm continuous_const
  have hPos : Ioc (0:ℝ) T ⊆ S := by
    intro u hu
    let v : Icc (0:ℝ) T := ⟨u,Ioc_subset_Icc_self hu⟩
    have hv : p u = v := projIcc_of_mem _ v.property
    have hd (β : ℝ) (hβ : β ∈ Icc (0:ℝ) 1) :
        HasDerivWithinAt (fun γ : ℝ => F (q γ) v) (d (q β) u) (Icc 0 1) β := by
      have hh := hDeriv (q β) v hu.1
      rwa [show (q β).val = β from congrArg Subtype.val (projIcc_of_mem _ hβ)] at hh
    have hbnd (β : ℝ) (_ : β ∈ Icc (0:ℝ) 1) : ‖d (q β) u‖ ≤ L := hBound (q β) u hu
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbnd
      (convex_Icc (0:ℝ) 1) a.property b.property
    change ‖F b (p u)-F a (p u)‖ ≤ k
    simpa only [hv,hq] using hm
  have ht : t.val ∈ closure (Ioc (0:ℝ) T) := by
    rw [closure_Ioc hT.ne]
    exact t.property
  have ht' := closure_minimal hPos hS ht
  change ‖F b (p t.val)-F a (p t.val)‖ ≤ k at ht'
  rwa [show p t.val = t from projIcc_of_mem _ t.property] at ht'

end LevyProbe
