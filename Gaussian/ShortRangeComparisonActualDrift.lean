module

public import Gaussian.ShortRangeComparisonActualCurvature
public import Gaussian.ShortRangeComparisonAnnularEnvelope
public import Gaussian.ShortRangeComparisonDriftEnvelope
public import Gaussian.ShortRangeComparisonExteriorEnvelope
public import Gaussian.ShortRangeComparisonExteriorMasses
public import Gaussian.ShortRangeComparisonInnerMask
public import Gaussian.ShortRangeComparisonNormalizedResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed time-scale estimate for the actual masked Cauchy comparison. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- `universalityperturbation2`: LSY v4 (3.114) for the actual nested
index mask and Cauchy comparison profile. The primitive inputs are
rigidity on the annular core, analytic height and mean norms, and small
exterior amplitudes. Exterior annular reciprocal gaps are estimated
using a larger classical corridor. -/
theorem abs_shortRangeKernelCauchyComparisonPaths_drift_add_energy_le
    {Ω : Type*} {n : ℕ} {start last : ℝ} (path : Ω → ShortRangeParticlePath n start last)
    (position r : ℝ → Ω → Fin n → ℝ) {left right large outerLeft outerRight : ℕ}
    {scale amplitude σ : ℝ} (hScale : 0 < scale) (hAmplitude : 0 ≤ amplitude) (hσ : σ^2 = 2 * scale)
    (hCount : scale * (n : ℝ) ≤ 1) (source : Fin n) (origin : ℝ)
    {mesh outerMesh : ℝ} (hMesh : 0 < mesh) (hOuterMesh : 0 < outerMesh)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    (hNormalize : scale = (density : ℝ) * mesh)
    (hCutoffLower : (large : ℝ) * mesh ≤ (cutoff : ℝ))
    (hCutoffUpper : (cutoff : ℝ) ≤ (large : ℝ) * mesh + mesh)
    {s₀ s₁ t δ B C E F J : ℝ} (h₀ : 0 < s₀) (h₁ : 0 < s₁) (hs₁ : s₁ ∈ Icc start last) (ht : s₁ ≤ t)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hC : 1 ≤ C) (hBC : B ≤ C)
    (h48 : 48 * (density : ℝ) * B ≤ C) (h6 : 6 * (density : ℝ) * B ≤ C) (h8 : 8 * (density : ℝ) ≤ C)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hJ : 0 ≤ J)
    (ω : Ω) (core : Finset (Fin n)) (extra reference : Fin n → ℝ)
    (hCore : ∀ i ∈ core, i.val ∈ Icc left right)
    (hCoreBuffer : ∀ i ∈ core, large ≤ i.val ∧ i.val + large < n)
    (hMiddle : left ≤ right) (hOuterLeft : outerLeft + large ≤ left) (hOuterRight : right + large ≤ outerRight)
    (hOrder : StrictMono (position t ω))
    (hRigid : ∀ i ∈ core, ∀ j : Fin n, Nat.dist i.val j.val ≤ large →
      |position t ω j - flatParticleGrid origin mesh j| ≤ δ)
    (hOuterRigid : ∀ j : Fin n, j.val ∈ Icc outerLeft outerRight →
      |position t ω j - reference j| ≤ δ * (outerMesh / mesh))
    (hOuterSpacing : ∀ i j : Fin n, i.val ∈ Icc outerLeft outerRight → j.val ∈ Icc outerLeft outerRight →
      outerMesh * (Nat.dist i.val j.val : ℝ) ≤ |reference i - reference j|)
    (hParticle : ∀ i, r t ω i =
      scale * (∑ j ∈ shortRangeIndexNeighbors left right large i, (position t ω i - position t ω j)⁻¹) + extra i)
    (hForceCore : ∀ i ∈ core, |extra i| ≤ F) (hForceExterior : ∀ i ∉ core, |extra i| ≤ J)
    (hSmall : 16 * (δ + mesh) ≤ min 1 (density : ℝ) * (t - s₁ + s₀))
    (hClock : (density : ℝ) * (t - s₁ + s₀) ≤ (cutoff : ℝ)) :
    let p := shortRangeKernelCauchyComparisonPaths path position r left right large scale amplitude source origin mesh
      density cutoff s₀ s₁
    let z := position t ω
    let rate := shortRangeIndexRate left right large scale z
    let age := t - s₁ + s₀
    let smoothing := min 1 (density : ℝ) * age
    let height := (t + s₁)⁻¹
    let w := shortRangeComparisonKernelWeight path left right large scale amplitude source s₁ ω
    let curvature (i : Fin n) := shortRangeComparisonCauchyCurvature (Real.toNNReal age) density cutoff origin mesh w (z i)
    let gapInv := (outerMesh / 2)⁻¹
    let exteriorGen := 2 * (B * height) * gapInv^2 +
      2 * (density : ℝ) * (cutoff : ℝ) * (B * (height / smoothing^2))
    let exteriorDrift := (n : ℝ) * gapInv
    (∀ x, |p.profile.value t ω x| ≤ B * height) →
    (∀ x, |p.profile.grad t ω x| ≤ B * (height / smoothing)) →
    (∀ x, |p.profile.hess t ω x| ≤ B * (height / smoothing^2)) →
    (∀ i ∈ core, |p.diff t ω i| ≤ B * height) →
    scale * (∑ i ∈ core, |p.diff t ω i|) ≤ B →
    scale * (∑ i ∈ core, |p.grad t ω i|) ≤ B / smoothing →
    scale * (∑ i ∈ core, curvature i) ≤ B / smoothing^2 →
    (∀ i ∉ core, |p.diff t ω i| ≤ E ∧ |p.grad t ω i| ≤ E ∧ |p.hess t ω i| ≤ E) →
    (∀ i ∉ core, ∀ j, shortRangeIndexAdjacent left right large i j →
      ∀ u ∈ uIcc (z i) (z j), |p.profile.hess t ω u| ≤ E) →
    |p.drift scale σ t ω + scale * shortRangeDirichletEnergy rate (p.diff t ω)| ≤
      (1/5 : ℝ) * (scale * shortRangeDirichletEnergy rate (p.diff t ω)) +
      (29 * C^3 * Real.sqrt ((δ + mesh) / smoothing) + 2 * C^2 * F) * (height / smoothing) +
      2 * (scale * (((n : ℝ) * E^2) / (4 * (1/10 : ℝ)) + 2 * ((n : ℝ) * E * E)) +
        E * (exteriorGen + E * (scale * exteriorDrift + J))) + 2 * scale * (E * E + E^2) := by
  intro p z rate age smoothing height w curvature gapInv exteriorGen exteriorDrift
    hVal hGrad hHess hV hVMass hGMass hCMass hExterior hSegments
  have hAge : 0 < age := by dsimp only [age]; linarith only [ht,h₀]
  have hSmooth : 0 < smoothing := mul_pos (lt_min zero_lt_one hDensity) hAge
  have hHeight : 0 ≤ height := inv_nonneg.mpr (add_pos (h₁.trans_le ht) h₁).le
  have hMeshWidth : mesh ≤ δ + mesh := le_add_of_nonneg_left hδ
  have hWidthSmall : δ + mesh ≤ smoothing := by linarith only [hSmall,hMesh,hδ]
  obtain ⟨k,hk,hkLarge,hkRigid,hkNear,hAnnulus,hUpper⟩ :=
    exists_shortRangeComparisonInnerMask hMesh hδ hAge hDensity hSmall hClock hCutoffUpper
  let a : ℝ := (k : ℝ) * mesh
  let near := shortRangeIndexInverseGap left right k z
  let far := shortRangeIndexAnnularInverseGap left right k large z
  let degree (i : Fin n) : ℝ := (shortRangeIndexNeighbors left right k i).card
  let degreeMax : ℝ := 2 * (k : ℝ) + 1
  let G (i : Fin n) := |scale * shortRangeGenerator (fun j k => (far j k)^2) (p.value t ω) i - p.timeDeriv t ω i|
  let A (i : Fin n) := |∑ j, far i j|
  let C₀ (i : Fin n) := if i ∈ core then curvature i else E
  let Q := C * (((δ + mesh) / a) * (height / smoothing) + (a / smoothing) * (height / smoothing))
  let R := (C * ((δ + mesh) / a)) / scale
  have ha : 0 < a := by unfold a; positivity
  have hMeshA : mesh ≤ a := by
    apply (le_mul_iff_one_le_left hMesh).mpr
    exact_mod_cast hk
  have hProfileC := shortRangeKernelCauchyComparisonPaths_curvature path position r hScale.le hAmplitude source origin
    hMesh.le hDensity hCutoff h₀ hs₁ ht hE hkNear ω core hCore
    (fun i hi j hj => hRigid i hi j (hj.trans hkLarge))
    (fun i hi j hGap u hu => hSegments i hi j
      (shortRangeIndexAdjacent_mono hkLarge (show shortRangeIndexAdjacent left right k i j from by
        by_contra h
        exact hGap (by simp only [shortRangeIndexInverseGap,ite_eq_right h]))) u hu)
  have hCMass' : scale * (∑ i ∈ core, C₀ i) ≤ B / smoothing^2 := by
    have hEq : (∑ i ∈ core, C₀ i) = ∑ i ∈ core, curvature i :=
      Finset.sum_congr rfl fun i hi => ite_eq_left hi
    rwa [hEq]
  have hCoreAnn (i : Fin n) (hi : i ∈ core) : G i ≤ Q ∧ A i ≤ R := by
    have hA := shortRangeKernelCauchyComparisonPaths_bulk_annular path position r source origin hDensity hCutoff h₀ ht
      ω (hCore i hi) hk hkLarge (hCoreBuffer i hi).1 (hCoreBuffer i hi).2 hMesh hδ hNormalize
      hCutoffLower hCutoffUpper (by linarith only [hkRigid]) (hRigid i hi) hGrad hHess
    have hFar := shortRangeComparison_annular_defects_le_envelope hMesh.le hδ ha hMeshA hSmooth hHeight
      density.coe_nonneg (by positivity : 0 ≤ B * (height / smoothing))
      (by positivity : 0 ≤ B * (height / smoothing^2)) le_rfl le_rfl hA.1 hA.2 h48 h6 h8
    refine ⟨hFar.1,(le_div_iff₀ hScale).mpr ?_⟩
    change A i * scale ≤ C * ((δ + mesh) / a)
    rw [mul_comm (A i), show scale * A i = |scale * (∑ j, far i j)| by rw [abs_mul,abs_of_nonneg hScale.le]]
    exact hFar.2
  have hErrorOuter : 4 * (δ * (outerMesh / mesh)) ≤ outerMesh * (k : ℝ) := by
    apply (le_of_mul_le_mul_right · hMesh)
    rw [show 4 * (δ * (outerMesh / mesh)) * mesh = outerMesh * (4 * δ) by
      rw [div_eq_mul_inv]; field_simp]
    exact (mul_le_mul_of_nonneg_left hkRigid hOuterMesh.le).trans_eq (by ring)
  have hFGap (i j : Fin n) : |far i j| ≤ gapInv :=
    (abs_shortRangeIndexAnnularInverseGap_le_of_corridor hMiddle
      ((Nat.add_le_add_left hkLarge outerLeft).trans hOuterLeft)
      ((Nat.add_le_add_left hkLarge right).trans hOuterRight) hk z reference hOrder hOuterMesh hErrorOuter
      hOuterRigid hOuterSpacing i j).trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr (by
        have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hK := mul_le_mul_of_nonneg_left hk₁ hOuterMesh.le
        linarith only [hK,mul_one outerMesh]))
  have hDef : ∀ i : Fin n, G i ≤ exteriorGen ∧ A i ≤ exteriorDrift :=
    shortRangeKernelCauchyComparisonPaths_annularDefects_le path position r left right k large hScale.le hCount
      source origin mesh hDensity hCutoff h₀ ht ω (by positivity) (by positivity) hFGap hVal hHess
  have hC₀ : ∀ i, 0 ≤ C₀ i := hProfileC.1
  have hDeg (i : Fin n) (hi : i ∈ core) : degree i ≤ degreeMax := by
    change ((shortRangeIndexNeighbors left right k i).card : ℝ) ≤ 2 * (k : ℝ) + 1
    exact_mod_cast shortRangeIndexNeighbor_card_le_bulk (hCore i hi)
  have hDegExterior (i : Fin n) : degree i ≤ (n : ℝ) := by
    have hD := Finset.card_le_univ (shortRangeIndexNeighbors left right k i)
    rw [Fintype.card_fin] at hD
    change ((shortRangeIndexNeighbors left right k i).card : ℝ) ≤ (n : ℝ)
    exact_mod_cast hD
  have hCount' : scale * (Fintype.card (Fin n) : ℝ) ≤ 1 := by simpa only [Fintype.card_fin] using hCount
  have hExt := shortRange_scaled_exterior_residual_norms_le core (p.diff t ω) (p.grad t ω) C₀ degree G A extra
    hScale.le hCount' (Nat.cast_nonneg _) hE hE hE
    (by unfold exteriorGen; positivity) (by unfold exteriorDrift; positivity) hJ
    (fun i hi => (hExterior i hi).1) (fun i hi => (hExterior i hi).2.1)
    (fun i hi => by simp only [C₀,ite_eq_right hi,le_refl]) (fun i _ => hC₀ i) (fun i _ => hDegExterior i)
    (fun i _ => (hDef i).1) (fun i _ => (hDef i).2) hForceExterior
  have hExtIto := shortRange_scaled_exterior_ito_masses_le core (p.diff t ω) (p.grad t ω) (p.hess t ω)
    hScale.le hCount' hE hE hE (fun i hi => (hExterior i hi).1) (fun i hi => (hExterior i hi).2.1)
    (fun i hi => (hExterior i hi).2.2)
  have hNorm := shortRangeKernelCauchyComparisonPaths_normalized_residual_and_ito path position r hkLarge hScale.le
    source origin mesh density cutoff s₀ s₁ t ω core C₀ G A extra (by unfold degreeMax; positivity)
    (by positivity : 0 ≤ B * (height / smoothing)) (by positivity : 0 ≤ B * height)
    (by unfold Q; positivity) (by unfold R; positivity) hF hC₀ hParticle hProfileC.2.2 (fun _ => le_rfl)
    (fun _ => le_rfl) hDeg hProfileC.2.1 hV (fun i _ => hGrad (z i)) (fun i hi => (hCoreAnn i hi).1)
    (fun i hi => (hCoreAnn i hi).2) hForceCore hGMass hCMass' hVMass hExt.1 hExt.2.1 hExt.2.2 hExtIto.1 hExtIto.2
  have hDens3 : 3 * (density : ℝ) ≤ C := by linarith only [h8,density.coe_nonneg]
  have hDens2 : 2 * (density : ℝ) ≤ C := by linarith only [h8,density.coe_nonneg]
  have hDegreeCap : scale * degreeMax ≤ C * a := by
    have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h := mul_le_mul_of_nonneg_left (show degreeMax ≤ 3 * (k : ℝ) by unfold degreeMax; linarith) hScale.le
    refine h.trans ?_
    rw [hNormalize]
    calc
      _ = (3 * (density : ℝ)) * a := by unfold a; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hDens3 ha.le
  have hAnnularCap : scale * R ≤ C * ((δ + mesh) / a) := by
    unfold R
    rw [mul_comm scale,div_mul_cancel₀ _ hScale.ne']
  have hItoScale : 2 * scale ≤ C * mesh := by
    rw [hNormalize,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hDens2 hMesh.le
  exact abs_shortRangeComparisonEnergyDrift_add_energy_le_envelope p rate
    (shortRangeIndexRate_comm left right large scale z) t ω hScale.le hσ hMesh.le hMeshWidth ha hSmooth hWidthSmall
    hHeight hC hF (by positivity) (by positivity) (by positivity) (by positivity) (by unfold R; positivity) hF hB
    hAnnulus hUpper hDegreeCap (mul_le_mul_of_nonneg_right hBC (by positivity))
    (div_le_div_of_nonneg_right hBC hSmooth.le) (mul_le_mul_of_nonneg_right hBC hHeight)
    (div_le_div_of_nonneg_right hBC (sq_nonneg _)) le_rfl hAnnularCap le_rfl hBC hItoScale (fun _ => rfl)
    hNorm.1 hNorm.2.1 hNorm.2.2

end LevyProbe
