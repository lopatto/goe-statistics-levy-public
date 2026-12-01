module

public import Gaussian.ShortRangeClassicalCutoffObservations

/-! Integrating the exact relative classical velocity through time zero. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped Interval

namespace LevyProbe

/-- The closed-time classical derivatives in the original mixed law
give the scalar integral used by the adapted cutoff center. -/
theorem shortRange_classical_relative_integral {T : ℝ} (hT : 0 ≤ T)
    (anchor origin rateAnchor rateOrigin : C(Icc (0:ℝ) T,ℝ))
    (hDeriv : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt
      (fun s => anchor (projIcc 0 T hT s)-origin (projIcc 0 T hT s))
      (rateOrigin t-rateAnchor t) (Icc 0 T) t.val)
    (t : Icc (0:ℝ) T) :
    let zero : Icc (0:ℝ) T := ⟨0,left_mem_Icc.mpr hT⟩
    (anchor t-origin t)-(anchor zero-origin zero) =
      ∫ s in (0:ℝ)..t.val, (rateOrigin-rateAnchor) (projIcc 0 T hT s) := by
  intro originTime
  let p (s : ℝ) := projIcc (0:ℝ) T hT s
  let f (s : ℝ) := anchor (p s)-origin (p s)
  let v (s : ℝ) := (rateOrigin-rateAnchor) (p s)
  have hF : Continuous f :=
    (anchor.continuous.comp continuous_projIcc).sub (origin.continuous.comp continuous_projIcc)
  have hV : Continuous v := (rateOrigin-rateAnchor).continuous.comp continuous_projIcc
  have hD (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t.val) : HasDerivAt f (v s) s := by
    have hsT : s ∈ Ioo (0:ℝ) T := ⟨hs.1,hs.2.trans_le t.property.2⟩
    have hMem := Ioo_subset_Icc_self hsT
    have h := (hDeriv ⟨s,hMem⟩).hasDerivAt (Icc_mem_nhds hsT.1 hsT.2)
    simpa only [v,p,projIcc_of_mem _ hMem,ContinuousMap.sub_apply] using h
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    hF.continuousOn hD (hV.intervalIntegrable 0 t.val)
  change _ = ∫ s in (0:ℝ)..t.val, v s
  rw [hInt]
  simp only [f,p,projIcc_of_mem _ t.property,projIcc_of_mem _ originTime.property,originTime]

end LevyProbe
