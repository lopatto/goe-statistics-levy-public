module

public import Gaussian.ShortRangeComparisonActualNativeDrift
public import Gaussian.ShortRangeComparisonNativeInitialMean
public import Gaussian.ShortRangeComparisonNativeSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial and signed energy bounds from the native deterministic path estimates. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 340000

open Set Filter
open scoped NNReal

namespace LevyProbe

universe u

/-- Under the native broad spacings and flat core, the initial
energy mean and signed energy drift use fixed constants independent
of the path and the auxiliary start. -/
theorem exists_shortRangeComparison_native_energy_inputs
    {ρlo ρhi cap peakConstant η Ktail exponent : ℝ}
    (hρlo : 0 < ρlo) (hρhi : 0 < ρhi) (hCap : 0 < cap) (hPeak : 0 ≤ peakConstant)
    (hη : 0 < η) (hη₁ : 2*η ≤ 1) (hKtail : 0 < Ktail) (hExp : 4 ≤ exponent) :
    ∃ Kmean > 0, ∃ Kc > 0, ∃ Ke > 0,
      ∀ {Ω : Type u} {n : ℕ} (_hn : 16 ≤ n) {last : ℝ}
        (path : Ω → ShortRangeParticlePath n 0 last)
        (position r force reference : ℝ → Ω → Fin n → ℝ)
        (left right ell coreRadius outerLeft outerRight : ℕ) (_hEll : 0 < ell)
        (center source : Fin n) (_hCenter : center.val = (n-1)/2) (origin : ℝ)
        {δ : ℝ} (_hδ : 0 ≤ δ) (_hδR : δ ≤ 1/(64*ρhi))
        {ρ cutoff : ℝ≥0} (_hρ : 0 < ρ) (_hCutoff : 0 < cutoff) (_hCutoff₁ : cutoff ≤ 1)
        (_hLo : ρlo ≤ (ρ:ℝ)) (_hHi : (ρ:ℝ) ≤ ρhi)
        {s₀ first : ℝ} (_h₀ : 0 < s₀) (_h₀₁ : s₀ ≤ first) (_h₀U : s₀ ≤ 1)
        (_hCount : 1 ≤ (n:ℝ)*s₀) (_hMic : (n:ℝ)⁻¹ ≤ s₀) (_hLast : 2*first ≤ last)
        (_hFirstRoom : (n:ℝ)*first ≤ (ell:ℝ))
        (_hClock₀ : (ρ:ℝ)*s₀ ≤ (cutoff:ℝ))
        (_hExp₀ : Real.exp ((2*s₀*(ρ:ℝ)-1/(64*ρhi))/(cutoff:ℝ)) ≤ (n:ℝ)⁻¹)
        (_hCoreLeft : coreRadius ≤ center.val) (_hCoreRight : center.val+coreRadius+ell < n)
        (_hCoreRank : coreRadius ≤ n/8)
        (_hMaskLeft : left ≤ center.val-coreRadius) (_hMaskRight : center.val+coreRadius ≤ right)
        (_hMask : left ≤ right) (_hOuterLeft : outerLeft+ell ≤ left) (_hOuterRight : right+ell ≤ outerRight)
        (ω : Ω) (_hDistinct : path ω ∈ shortRangeDistinctParticlePaths n 0 last)
        (_hPosition : ∀ t : Icc (0:ℝ) last, position t.val ω = path ω t),
        let N := (n:ℝ)
        let G := N^η
        let mesh := (N*(ρ:ℝ))⁻¹
        let outerMesh := (N*cap)⁻¹
        let core := Finset.univ.filter (fun i : Fin n => i.val ∈ Icc (center.val-coreRadius) (center.val+coreRadius))
        let E := Ktail*N^(-(1+exponent))
        let peak := peakConstant*G^2
        let p (s : ℝ) := shortRangeKernelCauchyComparisonPaths path position r left right ell N⁻¹ N
          source origin mesh ρ cutoff s₀ s
        let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right ell N⁻¹ (path ω))
        let rate (t : ℝ) := shortRangeIndexRate left right ell N⁻¹ (position t ω)
        (ell:ℝ)*mesh ≤ (cutoff:ℝ) → (cutoff:ℝ) ≤ (ell:ℝ)*mesh+mesh →
        E ≤ 1 → E^2 ≤ Ktail/N →
        (∀ t ∈ Icc first last, StrictMono (position t ω)) →
        (∀ t ∈ Icc first last, ∀ i, Nat.dist i.val center.val ≤ coreRadius+ell →
          |position t ω i-flatParticleGrid origin mesh i| ≤ δ) →
        (∀ t ∈ Icc first last, ∀ i, i.val ∈ Icc outerLeft outerRight →
          |position t ω i-reference t ω i| ≤ δ*(outerMesh/mesh)) →
        (∀ t ∈ Icc first last, ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight →
          j.val ∈ Icc outerLeft outerRight → outerMesh*(Nat.dist i.val j.val:ℝ) ≤ |reference t ω i-reference t ω j|) →
        (∀ t ∈ Icc first last, ∀ i, r t ω i =
          N⁻¹*(∑ j ∈ shortRangeIndexNeighbors left right ell i, (position t ω i-position t ω j)⁻¹)+force t ω i) →
        (∀ t ∈ Icc first last, ∀ i ∈ core, force t ω i = 0) →
        (∀ t ∈ Icc first last, ∀ i ∉ core, |force t ω i| ≤ N^exponent) →
        δ ≤ Real.pi*(ρ:ℝ)*s₀ →
        (∀ s ∈ Icc first (2*first), ∀ t ∈ Icc s last,
          16*(δ+mesh) ≤ min 1 (ρ:ℝ)*(t-s+s₀) ∧ (ρ:ℝ)*(t-s+s₀) ≤ (cutoff:ℝ)) →
        (∀ i, U 0 first i source ≤ peak/(N*first)) →
        (∀ s ∈ Icc first (2*first), ∀ t ∈ Icc s last, ∀ i, (p s).weight t ω i ≤ peak/t) →
        (∀ s ∈ Icc first (2*first), ∀ t ∈ Icc s last,
          (∀ i ∉ core, |(p s).diff t ω i| ≤ E ∧ |(p s).grad t ω i| ≤ E ∧ |(p s).hess t ω i| ≤ E) ∧
          (∀ i ∉ core, ∀ j, shortRangeIndexAdjacent left right ell i j →
            ∀ v ∈ uIcc (position t ω i) (position t ω j), |(p s).profile.hess t ω v| ≤ E)) →
        ((∫ s in first..(2*first), N⁻¹*(∑ i, ((p s).diff s ω i)^2))/(2*first-first) ≤
          (Kmean*G^6/first)*((Real.sqrt (N*s₀))⁻¹+s₀/first)+Ke/N) ∧
        ∀ s ∈ Icc first (2*first), ∀ t ∈ Icc s last,
          let Q := N⁻¹*shortRangeDirichletEnergy (rate t) ((p s).diff t ω)
          |(p s).drift N⁻¹ (Real.sqrt (2*N⁻¹)) t ω+Q| ≤ (1/5:ℝ)*Q+
            (Kc*G^6)*Real.sqrt ((δ+mesh)/(min 1 (ρ:ℝ)*(t-s+s₀)))*
              ((t+s)⁻¹/(min 1 (ρ:ℝ)*(t-s+s₀)))+Ke/N := by
  obtain ⟨Kmean,hKm,hMean⟩ := exists_shortRangeComparison_actual_native_initial_mean
    (ρhi := ρhi) hρlo hPeak
  let L := 2*(Real.pi+1)
  let b := Real.pi*ρlo
  let mass := ρlo⁻¹
  let Kp (P : ℝ) (k : ℕ) := 4*(3*Real.exp L*((k.factorial:ℝ)/b^k))*max (2*P) (mass/(Real.pi*b))
  let J₀ := 18*Real.exp L*mass
  let J₂ := 108*Real.exp L*mass
  let Base := 1+2*peakConstant+Kp peakConstant 0+Kp peakConstant 1+Kp peakConstant 2+
    1+ρhi*(J₀+J₀/b+J₂/b^2)
  let C := 1+Base+48*ρhi*Base+8*ρhi
  let K := 1+(min 1 ρlo)⁻¹+ρhi+2*cap+Base
  let P := 13+2*(2*K^3+2*K^4)+2*K+2
  let Kc := 29*C^3
  let Ke := Ktail*(P+1)
  have hBase : 0 ≤ Base := by unfold Base Kp J₀ J₂ L b mass; positivity
  have hC : 0 < C := by unfold C; positivity
  have hK : 1 ≤ K := by
    have hInv : 0 ≤ (min 1 ρlo)⁻¹ := by positivity
    unfold K
    linarith only [hInv,hρhi,hCap,hBase]
  have hP : 0 ≤ P := by unfold P; positivity
  have hKpart : (min 1 ρlo)⁻¹ ≤ K ∧ ρhi ≤ K ∧ 2*cap ≤ K ∧ Base ≤ K := by
    have hInv : 0 ≤ (min 1 ρlo)⁻¹ := by positivity
    unfold K
    exact ⟨by linarith only [hρhi,hCap,hBase],by linarith only [hInv,hCap,hBase],
      by linarith only [hInv,hρhi,hBase],by linarith only [hInv,hρhi,hCap]⟩
  refine ⟨Kmean,hKm,Kc,by unfold Kc; positivity,Ke,by unfold Ke; positivity,?_⟩
  intro Ω n hn last path position r force reference left right ell coreRadius outerLeft outerRight hEll
    center source hCenter origin δ hδ hδR ρ cutoff hρ hCutoff hCutoff₁ hLo hHi s₀ first h₀ h₀₁ h₀U hCount
    hMic hLast hFirstRoom hClock₀ hExp₀ hCoreLeft hCoreRight hCoreRank hMaskLeft hMaskRight hMask hOuterLeft
    hOuterRight ω hDistinct hPosition N G mesh outerMesh core E peak p U rate hLowCut hHighCut hE₁ hE₂
    hOrder hRigid hOuterRigid hSpacing hParticle hZero hForce hδ₀ hClock hUPeak hWPeak hExterior
  have hN : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hN
  have hG : 1 ≤ G := Real.one_le_rpow hN hη.le
  have hG₂ : G^2 ≤ N := by
    unfold G
    rw [← Real.rpow_mul_natCast hn₀.le η 2]
    calc
      _ ≤ N^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith only [hη₁])
      _ = N := Real.rpow_one N
  have hDensity : 0 < (ρ:ℝ) := hρ
  have hM : 0 < mesh := inv_pos.mpr (mul_pos hn₀ hDensity)
  have hOuterM : 0 < outerMesh := inv_pos.mpr (mul_pos hn₀ hCap)
  have hMass : mesh*N ≤ mass := by
    unfold mesh mass
    rw [mul_inv,mul_comm N⁻¹,mul_assoc,inv_mul_cancel₀ hn₀.ne',mul_one]
    exact (inv_le_inv₀ hDensity hρlo).mpr hLo
  have hGap : (outerMesh/2)⁻¹ ≤ K*N := by
    calc
      _ = (2*cap)*N := by unfold outerMesh; field_simp [hn₀.ne',hCap.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hKpart.2.2.1 hn₀.le
  have hE : 0 ≤ E := by unfold E; positivity
  have hKE₁ : Ktail ≤ Ke := le_mul_of_one_le_right hKtail.le (le_add_of_nonneg_left hP)
  have hKE₂ : Ktail*P ≤ Ke := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hKtail.le
  have hFirst := h₀.trans_le h₀₁
  have hT (s : ℝ) (hs : s ∈ Icc first (2*first)) : s ∈ Icc (0:ℝ) last :=
    ⟨(hFirst.le.trans hs.1),hs.2.trans hLast⟩
  have hCore (i : Fin n) (hi : i ∈ core) : Nat.dist i.val center.val ≤ coreRadius := by
    have hi₁ : i.val ∈ Icc (center.val-coreRadius) (center.val+coreRadius) := by
      simpa only [core,Finset.mem_filter,Finset.mem_univ,true_and] using hi
    unfold Nat.dist
    have hL := hi₁.1
    have hR := hi₁.2
    omega
  have hLocal (t : ℝ) (ht : t ∈ Icc first last) (i : Fin n) (hi : i ∈ core) (j : Fin n)
      (hj : Nat.dist i.val j.val ≤ ell) : |position t ω j-flatParticleGrid origin mesh j| ≤ δ := by
    apply hRigid t ht j
    have hh := Nat.dist.triangle_inequality j.val i.val center.val
    rw [Nat.dist_comm j.val i.val] at hh
    exact hh.trans ((add_le_add hj (hCore i hi)).trans_eq (add_comm _ _))
  have hEdge (s : ℝ) (hs : s ∈ Icc first (2*first)) (i : Fin n) (hi : i ∈ core) :
      1/(64*ρhi) < position s ω i-origin ∧ 1/(64*ρhi) < origin+N*mesh-position s ω i := by
    refine shortRange_centered_flat_grid_position_margin hn center i hCenter ((hCore i hi).trans hCoreRank)
      origin (position s ω i) hρhi ?_ hδR ?_
    · unfold mesh
      rw [mul_comm ρhi N]
      exact (inv_le_inv₀ (mul_pos hn₀ hρhi) (mul_pos hn₀ hDensity)).mpr
        (mul_le_mul_of_nonneg_left hHi hn₀.le)
    · exact hRigid s ⟨hs.1,(hT s hs).2⟩ i ((hCore i hi).trans (Nat.le_add_right _ _))
  constructor
  · refine (hMean path position r left right ell hEll source origin hρ hCutoff hLo hHi rfl h₀ h₀₁ h₀U hLast
      hCount hFirstRoom hE hG hClock₀ hExp₀ ω core hDistinct hPosition
      (fun s hs => hOrder s ⟨hs.1,(hT s hs).2⟩)
      (fun s hs i hi j hj => (hLocal s ⟨hs.1,(hT s hs).2⟩ i hi j hj).trans hδ₀)
      (fun s hs i hi => (hEdge s hs i hi).1) (fun s hs i hi => (hEdge s hs i hi).2)
      (fun s hs i hi => ((hExterior s hs s ⟨le_rfl,(hT s hs).2⟩).1 i hi).1) hUPeak).trans ?_
    exact add_le_add le_rfl (hE₂.trans (div_le_div_of_nonneg_right hKE₁ hn₀.le))
  · intro s hs t ht Q
    have hTime : t ∈ Icc first last := ⟨hs.1.trans ht.1,ht.2⟩
    have hCoreMask (i : Fin n) (hi : i ∈ core) : i.val ∈ Icc left right := by
      have hi₁ : i.val ∈ Icc (center.val-coreRadius) (center.val+coreRadius) := by
        simpa only [core,Finset.mem_filter,Finset.mem_univ,true_and] using hi
      exact ⟨hMaskLeft.trans hi₁.1,hi₁.2.trans hMaskRight⟩
    have hBuffer (i : Fin n) (hi : i ∈ core) : ell ≤ i.val ∧ i.val+ell < n := by
      have hh := (hCoreMask i hi).1
      have hI := (hCore i hi)
      unfold Nat.dist at hI
      omega
    have hSlope := hClock s hs t ht
    have hOutside := hExterior s hs t ht
    have hJ : 0 ≤ N^exponent := Real.rpow_nonneg hn₀.le _
    have hPeak₀ : 0 ≤ peak := by unfold peak; positivity
    have hRaw := abs_shortRangeComparison_actual_native_drift_le path position r source origin hOuterM hρ hCutoff
      hCutoff₁ hρlo hLo hHi rfl hMass hN hPeak₀ hPeak hG hG₂ (le_refl _) hLowCut hHighCut h₀ (h₀₁.trans hs.1)
      (hT s hs) ht hMic hδ hE hE₁ hJ (le_refl _) hExp hK hKtail.le hKpart.1 hKpart.2.1 hGap
      (le_refl E) ω core (force t ω) (reference t ω) hCoreMask hBuffer hMask hOuterLeft hOuterRight
      (hOrder t hTime) (hLocal t hTime) (hOuterRigid t hTime) (hSpacing t hTime) (hParticle t hTime)
      (hZero t hTime) (hForce t hTime) hSlope.1 hSlope.2 hKpart.2.2.2
      (hWPeak s hs s ⟨le_rfl,(hT s hs).2⟩) (hWPeak s hs t ht) hOutside.1 hOutside.2
    refine hRaw.trans ?_
    exact add_le_add (add_le_add le_rfl (le_of_eq (mul_assoc _ _ _).symm))
      (div_le_div_of_nonneg_right hKE₂ hn₀.le)

end LevyProbe
