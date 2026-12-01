module

public import Gaussian.CanonicalMixedInnerAnchorData
public import Gaussian.CanonicalMixedRateLogBound
import Mathlib.Tactic.FieldSimp

/-! Physical classical rates and their rank-scale difference in the native force. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory

namespace LevyProbe

/-- The compact original-data center has the true physical negative
Stieltjes velocity at each interior time, using the same rate path that
is observed by the shortened Gaussian dynamics. -/
theorem hasDerivAt_shortRange_canonicalCenter
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T rank initial : ℝ} (hT : 0 ≤ T)
    (hData : CanonicalMixedInnerAnchorData μ E R T rank initial)
    (center rate : C(Icc (0:ℝ) T,ℝ)) :
    let q (t : ℝ) :=
      classicalSpectralLocation (fun e => (freeSpectralMeasureLaw μ t).real (Iic e)) rank
    (∀ t : Icc (0:ℝ) T, center t = q t.val) →
    (∀ t : Icc (0:ℝ) T, 0 < t.val →
      rate t = (freeSpectralMeasureStieltjes μ t.val ((center t):ℂ)).re) →
    ∀ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T), HasDerivAt
      (fun s => center (projIcc 0 T hT s)) (-rate ⟨t,Ioo_subset_Icc_self ht⟩) t := by
  intro q hCenter hRate t ht
  obtain ⟨_,v,_,hv,hDeriv⟩ := hData.velocity
  let t₀ : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self ht⟩
  have hV : rate t₀ = v t := by
    rw [hRate t₀ ht.1,hCenter t₀,hv t ⟨ht.1,ht.2.le⟩]
  have hD : HasDerivAt q (-v t) t :=
    (hDeriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  change HasDerivAt (fun s => center (projIcc 0 T hT s)) (-rate t₀) t
  rw [hV]
  apply hD.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [projIcc_of_mem _ hs]
  exact hCenter ⟨s,hs⟩

/-- The physical rate difference between two canonical labels is on the
original (rank distance)/(N t₀) scale in the sharp omitted-force estimate. -/
theorem abs_shortRange_classicalRate_sub_le_rank {m₀ m d C B b N t₀ : ℝ}
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (ht₀ : 0 < t₀)
    {x y : ℝ} (hRate : |m₀-m| ≤ (B/(b*t₀))*|x-y|)
    (hSpacing : |x-y| ≤ (C/N)*d) :
    |m₀-m| ≤ (B*C/b)*(d/(N*t₀)) := by
  calc
    _ ≤ (B/(b*t₀))*((C/N)*d) :=
      hRate.trans (mul_le_mul_of_nonneg_left hSpacing (div_nonneg hB (by positivity)))
    _ = _ := by field_simp


/-- Every measured canonical rank rate obeys the native logarithmic bound
through the closed initial endpoint. -/
theorem abs_shortRange_canonical_rate_le_log
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {E R T t₀ c D b P ρ₀ V N a : ℝ}
    (hT : 0 < T) (hR : 0 < R) (hc : 0 < c) (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hN : 2 ≤ N) (ha : 0 ≤ a) (hBase : N^(-a) ≤ t₀)
    (hData : CanonicalMixedBulkWindow μ E R T t₀ c D b V P ρ₀)
    (position rate : C(Icc (0:ℝ) T,ℝ))
    (hPosition : ∀ t : Icc (0:ℝ) T, position t ∈ Ioo (E-2*R) (E+2*R))
    (hRate : ∀ t : Icc (0:ℝ) T, 0 < t.val →
      rate t = (freeSpectralMeasureStieltjes μ t.val ((position t):ℂ)).re)
    (t : Icc (0:ℝ) T) :
    |rate t| ≤ ((P+1+7*V+5*a*V)/Real.log 2)*Real.log N := by
  let A := ((P+1+7*V+5*a*V)/Real.log 2)*Real.log N
  let v (s : ℝ) := rate (projIcc 0 T hT.le s)
  have hVcont : Continuous v := rate.continuous.comp continuous_projIcc
  have hNorm := (canonicalMixedBulkWindow_log_transform_and_velocity μ hT hR hc hV hP
    hN ha hBase hData).1
  let S : Set ℝ := {s | |v s| ≤ A}
  have hClosed : IsClosed S := isClosed_le hVcont.abs continuous_const
  have hSub : Ioc (0:ℝ) T ⊆ S := by
    intro s hs
    let z : Icc (0:ℝ) T := ⟨s,Ioc_subset_Icc_self hs⟩
    change |rate (projIcc 0 T hT.le s)| ≤ A
    rw [projIcc_of_mem _ z.property,hRate z hs.1]
    exact (Complex.abs_re_le_norm _).trans (hNorm s hs (position z) (hPosition z))
  have hAll : Icc (0:ℝ) T ⊆ S := by
    have h := closure_minimal hSub hClosed
    rwa [closure_Ioc hT.ne] at h
  have hAt := hAll t.property
  change |rate (projIcc 0 T hT.le t.val)| ≤ A at hAt
  rwa [projIcc_of_mem _ t.property] at hAt

end LevyProbe
