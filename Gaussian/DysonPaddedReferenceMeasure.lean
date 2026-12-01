module

public import Gaussian.DysonPaddedReferenceCells
public import Gaussian.DysonPaddedCenteredTrace

/-! The padded endpoint reference is exactly the compressed native reference plus remote atoms. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace LevyProbe

/-- Translating the label chart and applying the same energy compression
on every native rank gives exactly the native reference plus the padded
ghost atoms. The native part keeps its correct weight (N/(2N-1)). -/
theorem interpolationReferenceMeasure_dysonPadded_eq {n : ℕ} {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (center : Fin (n+1)) {lo hi : Fin (n+1)} (h : lo ≤ hi)
    {f : ℝ → ℝ} (hF : Measurable f) (x : Fin (n+1) → ℝ) (outer gap E : ℝ) :
    let M := ((2*n+1:ℕ):ℝ≥0∞)
    let N := ((n+1:ℕ):ℝ≥0∞)
    let a := dysonPaddedEnergyScale n
    let c := ((n-center.val:ℕ):ℝ)
    let A (u : ℝ) := a*(u-E)
    let ψ (u : ℝ) := A (f (u-c))
    let y := dysonPaddedCenteredInput center outer gap E x
    interpolationReferenceMeasure q (dysonPaddedRank center lo) (dysonPaddedRank center hi) ψ y =
      (N/M) • (interpolationReferenceMeasure q lo hi f x).map A +
        M⁻¹ • ∑ j : Fin n, Measure.dirac (y (dysonPaddedGhostRank center j)) := by
  classical
  intro M N a c A ψ y
  let l := dysonPaddedRank center lo
  let r := dysonPaddedRank center hi
  have hA : Measurable A := (measurable_id.sub_const E).const_mul _
  have hτ : Measurable (fun u : ℝ => u-c) := measurable_id.sub_const _
  have hΨ : Measurable ψ := hA.comp (hF.comp hτ)
  have hDim (i : Fin (n+1)) : ((dysonPaddedRank center i : Fin (2*n+1)):ℝ) = (i:ℝ)+c := by
    change ((dysonPaddedRank center i).val:ℝ) = _
    rw [dysonPaddedRank_val]
    dsimp [c]
    push_cast
    ring
  have hl : (l:ℝ) = (lo:ℝ)+c := hDim lo
  have hr : (r:ℝ) = (hi:ℝ)+c := hDim hi
  have hPoint (i : Fin (n+1)) : ψ (dysonPaddedRank center i) = A (f i) := by
    change A (f (((dysonPaddedRank center i:Fin (2*n+1)):ℝ)-c)) = _
    rw [hDim,add_sub_cancel_right]
  have hy (i : Fin (n+1)) : y (dysonPaddedRank center i) = A (x i) := by
    unfold y dysonPaddedCenteredInput A a
    rw [dysonPaddedStart_native]
  have hLabel : ((volume : Measure ℝ).restrict (Ico (l:ℝ) (r:ℝ))).map ψ =
      (((volume : Measure ℝ).restrict (Ico (lo:ℝ) (hi:ℝ))).map f).map A := by
    let V := (volume : Measure ℝ).restrict (Ico (l:ℝ) (r:ℝ))
    let U := (volume : Measure ℝ).restrict (Ico (lo:ℝ) (hi:ℝ))
    let τ (u : ℝ) := u-c
    have hShift : V.map τ = U := by
      dsimp only [V,U,τ]
      rw [hl,hr]
      exact map_volume_restrict_Ico_of_label_shift (lo:ℝ) (hi:ℝ) c
    change V.map ψ = (U.map f).map A
    calc
      _ = (V.map τ).map (A ∘ f) := (Measure.map_map (hA.comp hF) hτ).symm
      _ = _ := by rw [hShift,← Measure.map_map hA hF]
  let Γ := ((volume : Measure ℝ).restrict (Ico (lo:ℝ) (hi:ℝ))).map f +
    ENNReal.ofReal q • Measure.dirac (f lo)+ENNReal.ofReal (1-q) • Measure.dirac (f hi)+
    ∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (x i)
  let ghosts := ∑ j : Fin n, Measure.dirac (y (dysonPaddedGhostRank center j))
  have hAtom : (∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (x i)).map A =
      ∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (A (x i)) := by
    simp_rw [← Measure.mapₗ_apply_of_measurable hA,map_sum,Measure.mapₗ_apply_of_measurable hA,
      Measure.map_dirac' hA]
  have hMapΓ : Γ.map A =
      (((volume : Measure ℝ).restrict (Ico (l:ℝ) (r:ℝ))).map ψ) +
      ENNReal.ofReal q • Measure.dirac (ψ l)+ENNReal.ofReal (1-q) • Measure.dirac (ψ r)+
      ∑ i ∈ (Finset.Icc lo hi)ᶜ, Measure.dirac (A (x i)) := by
    unfold Γ
    simp only [Measure.map_add _ _ hA,Measure.map_smul _ hA.aemeasurable,Measure.map_dirac' hA]
    rw [hAtom,hLabel,hPoint,hPoint]
  have hM₀ : M ≠ 0 := by dsimp [M]; exact_mod_cast (Nat.succ_ne_zero (2*n))
  have hN₀ : N ≠ 0 := by dsimp [N]; exact_mod_cast (Nat.succ_ne_zero n)
  have hNInf : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hScale : (N/M)*N⁻¹ = M⁻¹ := by
    rw [div_eq_mul_inv,mul_right_comm,ENNReal.mul_inv_cancel hN₀ hNInf,one_mul]
  have hAtoms := sum_dysonPadded_exterior_dirac_eq center lo hi y
  simp_rw [hy] at hAtoms
  rw [interpolationReferenceMeasure_eq_mapped_labels_add_atoms hq₀ hq₁
    ((dysonPaddedRank center).monotone h) hΨ y,
    interpolationReferenceMeasure_eq_mapped_labels_add_atoms hq₀ hq₁ h hF x,
    Measure.map_smul _ hA.aemeasurable,hAtoms]
  change M⁻¹ • _ = (N/M) • (N⁻¹ • (Γ.map A)) + M⁻¹ • ghosts
  rw [smul_smul,hScale,hMapΓ,← smul_add]
  ac_rfl

end LevyProbe
