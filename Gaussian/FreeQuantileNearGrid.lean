module

public import Gaussian.FreeQuantileSpacing
public import Gaussian.NativeQuantileCumulatives
public import Gaussian.NearestClassicalRank
import Gaussian.NativeFreeDensityBounds

/-! A neighboring native rank lies in the same bulk interval and has the local grid expansion. -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace LevyProbe

/-- `universalityperturbation2`: the local positive density places a
neighboring rank in the bulk corridor. The same interval gives its
quadratic error around the grid centered at the given reference rank. -/
theorem freeQuantile_near_reference_grid_error {n : ℕ} (hn : 0 < n) (x : UpperEntries n)
    {s b R c L p q : ℝ} (hs : 0 < s) (hR : 0 < R) (hc : 0 < c) (hL : 0 ≤ L)
    (hFloor : ∀ z ∈ Icc (b-R) (b+R), c ≤ freeDensity x s z)
    (hLip : ∀ z ∈ Icc (b-R) (b+R), |freeDensity x s z-freeDensity x s b| ≤ L*|z-b|)
    (hRank : (∫ z in Iic b, freeDensity x s z) = p) (hq : |q| < c*R) :
    let v := sInf {u : ℝ | p+q ≤ ∫ z in Iic u, freeDensity x s z}
    |v-b| ≤ R ∧ (∫ z in Iic v, freeDensity x s z) = p+q ∧
      |v-b-q/freeDensity x s b| ≤ (L/c^3)*q^2 := by
  intro v
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let F (u : ℝ) := ∫ z in Iic u, freeDensity x s z
  let S := {u : ℝ | p+q ≤ F u}
  have hF : F = fun u : ℝ => freeBranchCDF (eigenvalue x) hs (u : ℂ) :=
    funext fun u => (freeBranchCDF_eq_integral_Iic_freeDensity hn x hs u).symm
  have hCont : Continuous F := by
    rw [hF]
    exact (continuous_freeBranchCDF (eigenvalue x) hs).comp Complex.continuous_ofReal
  have hMono : Monotone F := by
    rw [hF]
    exact monotone_freeBranchCDF (eigenvalue x) hs
  have hGrow (u : ℝ) (hu : u ∈ Icc (b-R) (b+R)) (w : ℝ) (hw : w ∈ Icc (b-R) (b+R))
      (huw : u ≤ w) : c*(w-u) ≤ F w-F u := by
    rw [hF]
    exact mul_sub_le_freeBranchCDF_sub_of_freeDensity_le hn x hs huw
      (fun z hz => hFloor z ⟨hu.1.trans hz.1,hz.2.trans hw.2⟩)
  have hb : b ∈ Icc (b-R) (b+R) := ⟨sub_le_self _ hR.le,le_add_of_nonneg_right hR.le⟩
  have hLR : b-R ≤ b+R := hb.1.trans hb.2
  have hLeft : F (b-R) < p+q := by
    have h := hGrow (b-R) (left_mem_Icc.mpr hLR) b hb hb.1
    rw [sub_sub_cancel,show F b = p from hRank] at h
    linarith only [h, hq, neg_le_abs q]
  have hRight : p+q ≤ F (b+R) := by
    have h := hGrow b hb (b+R) (right_mem_Icc.mpr hLR) hb.2
    rw [add_sub_cancel_left,show F b = p from hRank] at h
    linarith only [h,hq,le_abs_self q]
  have hLoc : |v-b| ≤ R := abs_sInf_cumulativeRank_sub_le_of_local_slope hMono hR.le hq (by
    rw [show F b = p from hRank, show p-(p+q) = -q by ring,abs_neg]) hGrow
  have hS₀ : S.Nonempty := ⟨b+R,hRight⟩
  have hSBdd : BddBelow S := by
    refine ⟨b-R,fun u hu => ?_⟩
    by_contra! h
    have hu' : p+q ≤ F u := hu
    exact (not_le_of_gt hLeft) (hu'.trans (hMono h.le))
  have hClosed : IsClosed S := isClosed_le continuous_const hCont
  have hvS : v ∈ S := hClosed.csInf_mem hS₀ hSBdd
  obtain ⟨w,_,hw⟩ := intermediate_value_Icc hLR hCont.continuousOn
    (show p+q ∈ Icc (F (b-R)) (F (b+R)) from ⟨hLeft.le,hRight⟩)
  have hwS : w ∈ S := hw.ge
  have hRankV : F v = p+q := le_antisymm ((hMono (csInf_le hSBdd hwS)).trans_eq hw) hvS
  have hv : v ∈ Icc (b-R) (b+R) := by
    obtain ⟨hl,hr⟩ := abs_le.mp hLoc
    exact ⟨by linarith only [hl],by linarith only [hr]⟩
  have hRegion := uIcc_subset_Icc hb hv
  have hGrid := abs_free_spacing_sub_rank_div_density_le hn x hs hc hL
    (fun u hu => hFloor u (hRegion hu)) (fun u hu => hLip u (hRegion hu)) hRank hRankV
  rw [add_sub_cancel_left] at hGrid
  exact ⟨hLoc,hRankV,hGrid⟩

end LevyProbe
