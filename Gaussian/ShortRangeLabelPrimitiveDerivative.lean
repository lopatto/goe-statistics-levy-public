module

public import Gaussian.ShortRangeMaskedPrimitiveDerivative
public import Gaussian.ShortRangePositiveTimeForcedEquation
import Gaussian.ShortRangeLabelFTC

/-! Local label differentiation for the time-integrated exterior forcing. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped unitInterval NNReal Interval

namespace LevyProbe

/-- At each interior safe label, the primitive derivative suffices for the exact
shortened variation equation on every positive-time subwindow. -/
theorem exists_shortRangeMaskedInterpolation_derivative_of_open_primitive
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (J : Fin n → Finset (Fin n)) (hJ : ∀ i j, j ∈ J i ↔ i ∈ J j)
    {N : ℝ} (hN : 0 ≤ N) {x y : Fin n → ℝ} {B : DysonWindowPath n T}
    {Z W : I → DysonWindowPath n T} (hZ : Continuous Z) {S : Set I} (hS : IsOpen S)
    (hW₀ : ∀ a, W a ⟨0,left_mem_Icc.2 hT⟩ = 0)
    (hSol : ∀ a ∈ S, AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
      (dysonInterpolateInitial a.val x y) (B+W a) (Z a))
    (hSep : ∀ a ∈ S, ∀ t, StrictMono (Z a t))
    {a : I} (haS : a ∈ S) (ha : a.val ∈ Ioo (0:ℝ) 1)
    {d : ℝ → Fin n → ℝ} (hd : IntervalIntegrable d volume 0 T) (hm : AEStronglyMeasurable d volume)
    (hc : ContinuousOn d (Ioc 0 T))
    (hW : HasDerivWithinAt (fun b : ℝ => W (projIcc 0 1 zero_le_one b))
      (dysonWindowIntegrableSignalPrimitive hT hd) (Icc 0 1) a.val) :
    ∃ D : DysonWindowPath n T,
      HasDerivAt (fun b : ℝ => Z (projIcc 0 1 zero_le_one b)) D a.val ∧
      D ⟨0,left_mem_Icc.2 hT⟩ = x-y ∧
      ∀ s r : ℝ, 0 < s → r ≤ T →
        ShortRangeForcedSolutionOn (fun t => shortRangeMaskedComparisonRate J N
          (extendDysonWindowPath hT (Z a) t) (extendDysonWindowPath hT (Z a) t)) d
          (extendDysonWindowPath hT D) (Icc s r) := by
  let q := projIcc (0:ℝ) 1 zero_le_one
  have hqa : q a.val = a := projIcc_of_mem _ a.property
  have hq : Continuous q := continuous_projIcc
  have hPre : IsOpen (q ⁻¹' S ∩ Ioo (0:ℝ) 1) := (hS.preimage hq).inter isOpen_Ioo
  have hA : a.val ∈ q ⁻¹' S ∩ Ioo (0:ℝ) 1 := ⟨by simpa only [mem_preimage,hqa] using haS,ha⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.1 (hPre.mem_nhds hA)
  let l := a.val-ε/2
  let r := a.val+ε/2
  have hlr : l ≤ r := by dsimp [l,r]; linarith only [hε]
  have haInner : a.val ∈ Ioo l r := by
    constructor <;> dsimp [l,r] <;> linarith only [hε]
  have hGood {b : ℝ} (hb : b ∈ Icc l r) : b ∈ q ⁻¹' S ∩ Ioo (0:ℝ) 1 := by
    apply hBall
    change dist b a.val < ε
    rw [Real.dist_eq,abs_lt]
    obtain ⟨h₁,h₂⟩ := hb
    dsimp [l,r] at h₁ h₂
    constructor <;> linarith only [h₁,h₂,hε]
  let p := projIcc l r hlr
  let Y (b : Icc l r) := Z (q b.val)
  let V (b : Icc l r) := W (q b.val)
  have hY : Continuous Y := (hZ.comp hq).comp continuous_subtype_val
  have hSol' (b : Icc l r) : AdditiveDriftWindowSolves hT (shortRangeMaskedDysonRepulsion J N)
      (dysonInterpolateInitial b.val x y) (B+V b) (Y b) := by
    have hb := (hGood b.property).2
    have h := hSol (q b.val) (hGood b.property).1
    rw [show (q b.val).val = b.val from congrArg Subtype.val
      (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hb))] at h
    exact h
  have hSep' (b : Icc l r) (t : Icc (0:ℝ) T) : StrictMono (Y b t) :=
    hSep (q b.val) (hGood b.property).1 t
  have hVEq (b : ℝ) (hb : b ∈ Icc l r) : V (p b) = W (q b) := by
    unfold p V
    rw [projIcc_of_mem _ hb]
  let a' : Icc l r := ⟨a.val,Ioo_subset_Icc_self haInner⟩
  let Φ := dysonWindowIntegrableSignalPrimitive hT hd
  have hΦ₀ : Φ ⟨0,left_mem_Icc.2 hT⟩ = 0 := intervalIntegral.integral_same
  have hForce : HasDerivWithinAt (fun b : ℝ => V (p b)) Φ (Icc l r) a'.val :=
    (hW.mono fun _ hb => Ioo_subset_Icc_self (hGood hb).2).congr hVEq (hVEq _ a'.property)
  obtain ⟨D,hD,hInit,hDiff⟩ := exists_shortRangeMaskedInterpolation_derivative_of_primitive
    hT J hJ hN hlr hY (fun b => hW₀ (q b.val)) hSol' hSep' a' hΦ₀ hForce
  have hNhd : Icc l r ∈ 𝓝 a.val := Icc_mem_nhds haInner.1 haInner.2
  have hEq : (fun b : ℝ => Z (q b)) =ᶠ[𝓝 a.val] (fun b : ℝ => Y (p b)) :=
    eventuallyEq_of_mem hNhd fun b hb => by unfold Y p; rw [projIcc_of_mem _ hb]
  refine ⟨D,(hD.hasDerivAt hNhd).congr_of_eventuallyEq hEq,hInit,?_⟩
  intro s u hs hu
  have hdc : ContinuousOn d (Icc s u) := hc.mono fun _ ht => ⟨hs.trans_le ht.1,ht.2.trans hu⟩
  have ho := ShortRangeForcedSolutionOn.of_shifted_integrable_primitive hT hs.le hu hd hm hdc hDiff
  simpa only [Y,a',hqa] using ho

end LevyProbe
