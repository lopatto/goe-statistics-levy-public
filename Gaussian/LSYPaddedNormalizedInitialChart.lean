module

public import Gaussian.LSYPaddedNativeInitialChart
public import Gaussian.DysonPaddedExactNativeMatch
public import Gaussian.DysonPaddedBroadLower

/-! Exact normalized chart data for the original arbitrary-rank padded carrier. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set

namespace LevyProbe

/-- The dimension-normalized LSY chart retains both actual native quantile
maps and has every compressed profile bound needed by the conditional
local law and the canonical rank dynamics. -/
theorem exists_eventually_lsy_padded_normalizedInitialChart {δ A : ℝ}
    (hδ : 0 < δ) (hA : 1 < A) :
    let c := min ((1/A)/Real.pi) (1/(2*Real.pi))
    let C := max (A/Real.pi) (1/Real.pi)
    let a := c/(32*C)
    let l := 1/C
    let L := 1/c
    ∃ B₁ B₂ : ℝ, 0 < a ∧ 0 < l ∧ 0 < L ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (u : UpperEntries (n+1)) (G g t₀ : ℝ),
      0 < G → G ≤ 1 → ((n+1:ℕ):ℝ)^(δ-1) ≤ g → RegularAt u 0 G g 10 A →
      ((n+1:ℕ):ℝ)^δ*g ≤ t₀ → t₀ ≤ ((n+1:ℕ):ℝ)^(-δ)*G^2 →
      (∀ i j, i ≠ j → symmetricFill u i j = 0) → ∀ (_ht₀ : 0 < t₀) (ix iy : Fin (n+1)),
      iy.val = n/2 → freeClassicalLocation u t₀ ix = 0 →
      freeDensity u t₀ 0 = semicircleDensity 0 →
      let center : Bool → Fin (n+1) := fun b => if b then ix else iy
      let N := ((n+1:ℕ):ℝ)
      let M := ((2*n+1:ℕ):ℝ)
      let κ := dysonPaddedEnergyScale n
      let p := if Even (n+1) then (1:ℝ) else 1/2
      ∃ lo hi : Bool → Fin (n+1), ∃ f : Bool → ℝ → ℝ,
        let lo' := dysonPaddedRank ix (lo true)
        let hi' := dysonPaddedRank ix (hi true)
        let F (b : Bool) := dysonPaddedLabel (center b) (f b)
        let I := Icc (lo':ℝ) (hi':ℝ)
        let J := Ioo (lo':ℝ) (hi':ℝ)
        lo' < hi' ∧ dysonPaddedMiddle n ∈ Icc lo' hi' ∧
        lo' = dysonPaddedRank iy (lo false) ∧ hi' = dysonPaddedRank iy (hi false) ∧
        (∀ i ∈ Icc (lo true) (hi true), f true i = freeClassicalLocation u t₀ i ∧ |f true i| ≤ G/16) ∧
        (∀ i ∈ Icc (lo false) (hi false), |f false i| ≤ G/16 ∧
          semicircleCumulativeMass (f false i) = ((i:ℝ)+p)/N) ∧
        (∀ b, Continuous (F b) ∧ F b (dysonPaddedMiddle n:ℝ) = 0 ∧
          F b lo' ≤ -(a*(κ*G)) ∧ a*(κ*G) ≤ F b hi' ∧ ∀ x ∈ I, |F b x| ≤ κ*G/16) ∧
        ∀ α ∈ Icc (0:ℝ) 1,
          let Ψ := affineSpectralPosition (F false) (fun x => F true x-F false x) α
          Continuous Ψ ∧ StrictMonoOn Ψ I ∧
          (∀ x ∈ I, ∀ y ∈ I, |Ψ x-Ψ y| ≤ (L/M)*|x-y|) ∧
          deriv Ψ (dysonPaddedMiddle n:ℝ) = (M*semicircleDensity 0)⁻¹ ∧
          ∀ x ∈ J, DifferentiableAt ℝ Ψ x ∧ DifferentiableAt ℝ (deriv Ψ) x ∧
            DifferentiableAt ℝ (deriv (deriv Ψ)) x ∧ deriv Ψ x ∈ Icc (l/M) (L/M) ∧
            |deriv (deriv Ψ) x| ≤ B₁/(M^2*(κ*t₀)) ∧
            |deriv (deriv (deriv Ψ)) x| ≤ B₂/(M^3*(κ*t₀)^2) := by
  intro c C a l L
  obtain ⟨B₁,B₂,hc,hC,ha,hB₁,hB₂,hChart⟩ := exists_eventually_lsy_padded_nativeInitialChart hδ hA
  refine ⟨B₁,B₂,ha,by unfold l; positivity,by unfold L; positivity,hB₁,hB₂,?_⟩
  filter_upwards [hChart] with n hChart
  intro u G g t₀ hG hG₁ hg hReg ht₀₁ ht₀₂ hDiag ht₀ ix iy hIy hCenter hDensity center N M κ p
  obtain ⟨k,lo,hi,ff,hk,hkU,hRanks,hLo,hHi,hF,hX,hY,hAll⟩ :=
    hChart u G g t₀ hG hG₁ hg hReg ht₀₁ ht₀₂ hDiag ht₀ ix iy hIy hCenter hDensity
  let lo' := dysonPaddedRank ix (lo true)
  let hi' := dysonPaddedRank ix (hi true)
  let F (b : Bool) := dysonPaddedLabel (center b) (ff b)
  let I := Icc (lo':ℝ) (hi':ℝ)
  let J := Ioo (lo':ℝ) (hi':ℝ)
  let Y (v : ℝ) := ff false (v-(ix:ℝ)+(iy:ℝ))
  let Φ := fun α => affineSpectralPosition Y (fun x => ff true x-Y x) α
  have hY₀ : Φ 0 = Y := by funext x; simp [Φ,affineSpectralPosition]
  have hX₁ : Φ 1 = ff true := by funext x; simp [Φ,affineSpectralPosition]
  have hEnd (b : Bool) : ff b (lo b:ℝ) ≤ -(a*G) ∧ a*G ≤ ff b (hi b:ℝ) := by
    cases b
    · have h := hAll 0 (left_mem_Icc.2 zero_le_one)
      change Φ 0 (lo true:ℝ) ≤ -(a*G) ∧ a*G ≤ Φ 0 (hi true:ℝ) ∧ _ at h
      rw [hY₀] at h
      have hl : (lo true:ℝ)-(ix:ℝ)+(iy:ℝ) = (lo false:ℝ) := by
        have hL := (hRanks true).2.2.1
        have hR := (hRanks false).2.2.1
        change (lo true:ℝ) = (ix:ℝ)-(k:ℝ) at hL
        change (lo false:ℝ) = (iy:ℝ)-(k:ℝ) at hR
        linarith only [hL,hR]
      have hh : (hi true:ℝ)-(ix:ℝ)+(iy:ℝ) = (hi false:ℝ) := by
        have hL := (hRanks true).2.2.2
        have hR := (hRanks false).2.2.2
        change (hi true:ℝ) = (ix:ℝ)+(k:ℝ) at hL
        change (hi false:ℝ) = (iy:ℝ)+(k:ℝ) at hR
        linarith only [hL,hR]
      simpa only [Y,hl,hh] using (show Y (lo true:ℝ) ≤ -(a*G) ∧ a*G ≤ Y (hi true:ℝ) from
        ⟨h.1,h.2.1⟩)
    · have h := hAll 1 (right_mem_Icc.2 zero_le_one)
      change Φ 1 (lo true:ℝ) ≤ -(a*G) ∧ a*G ≤ Φ 1 (hi true:ℝ) ∧ _ at h
      rw [hX₁] at h
      exact ⟨h.1,h.2.1⟩
  have hEnd' := dysonPaddedLabel_endpoints center lo hi ff hLo hHi
    (fun b => (hF b).2) (fun b => (hEnd b).1) (fun b => (hEnd b).2)
  have hWidth : lo true < hi true := (hRanks true).1.trans (hRanks true).2.1
  have hWidth' : lo' < hi' := (dysonPaddedRank ix).strictMono hWidth
  have hMid : dysonPaddedMiddle n = dysonPaddedRank ix ix :=
    (dysonPaddedRank_self_eq_middle ix).symm
  have hMid₀ : (dysonPaddedMiddle n:ℝ) = (n:ℝ) := rfl
  have hI : (lo':ℝ) ≤ (hi':ℝ) := by exact_mod_cast hWidth'.le
  have hκ := dysonPaddedEnergyScale_pos n
  have hlN : 1/(N*C)=l/N := by unfold l; rw [div_div,mul_comm C N]
  have hLN : 1/(N*c)=L/N := by unfold L; rw [div_div,mul_comm c N]
  have hProfile (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1) :
      let Ψ := affineSpectralPosition (F false) (fun x => F true x-F false x) α
      Continuous Ψ ∧ StrictMonoOn Ψ I ∧
      (∀ z ∈ J, DifferentiableAt ℝ Ψ z ∧ DifferentiableAt ℝ (deriv Ψ) z ∧
        DifferentiableAt ℝ (deriv (deriv Ψ)) z ∧ deriv Ψ z ∈ Icc (l/M) (L/M) ∧
        |deriv (deriv Ψ) z| ≤ B₁/(M^2*(κ*t₀)) ∧
        |deriv (deriv (deriv Ψ)) z| ≤ B₂/(M^3*(κ*t₀)^2)) ∧
      (∀ v ∈ I, ∀ w ∈ I, |Ψ v-Ψ w| ≤ (L/M)*|v-w|) ∧
      deriv Ψ (n:ℝ) = (M*semicircleDensity 0)⁻¹ := by
    let h := hAll α hα
    have hShape (z : ℝ) (hz : z ∈ Ioo (lo true:ℝ) (hi true:ℝ)) :
        DifferentiableAt ℝ (Φ α) z ∧ DifferentiableAt ℝ (deriv (Φ α)) z ∧
        DifferentiableAt ℝ (deriv (deriv (Φ α))) z ∧
        deriv (Φ α) z ∈ Icc (l/N) (L/N) ∧
        |deriv (deriv (Φ α)) z| ≤ B₁/(N^2*t₀) ∧
        |deriv (deriv (deriv (Φ α))) z| ≤ B₂/(N^3*t₀^2) := by
      rw [← hlN,← hLN]
      exact h.2.2.2.2.2 z hz
    have hLip (v : ℝ) (hv : v ∈ Icc (lo true:ℝ) (hi true:ℝ))
        (w : ℝ) (hw : w ∈ Icc (lo true:ℝ) (hi true:ℝ)) :
        |Φ α v-Φ α w| ≤ (L/N)*|v-w| := by
      rw [← hLN]
      exact h.2.2.2.1 v hv w hw
    exact dysonPaddedLabel_affine_profile (c:=l) (C:=L) (B₁:=B₁) (B₂:=B₂) (L:=L)
      center (lo:=lo true) (hi:=hi true) ff ht₀
      (fun b => (hF b).1) h.2.2.1 h.2.2.2.2.1 hShape hLip
  have hPure (b : Bool) : StrictMonoOn (F b) I := by
    cases b
    · have h := (hProfile 0 (left_mem_Icc.2 zero_le_one)).2.1
      have he : affineSpectralPosition (F false) (fun x => F true x-F false x) 0 = F false := by
        funext x; simp [affineSpectralPosition]
      change StrictMonoOn (affineSpectralPosition (F false) (fun x => F true x-F false x) _) I at h
      rwa [he] at h
    · have h := (hProfile 1 (right_mem_Icc.2 zero_le_one)).2.1
      have he : affineSpectralPosition (F false) (fun x => F true x-F false x) 1 = F true := by
        funext x; simp [affineSpectralPosition]
      change StrictMonoOn (affineSpectralPosition (F false) (fun x => F true x-F false x) _) I at h
      rwa [he] at h
  have hApprox (b : Bool) : |ff b (lo b:ℝ)| ≤ G/16 ∧ |ff b (hi b:ℝ)| ≤ G/16 := by
    cases b
    · have h := (hRanks false).1.le.trans (hRanks false).2.1.le
      exact ⟨(hY (lo false) ⟨le_rfl,h⟩).1,(hY (hi false) ⟨h,le_rfl⟩).1⟩
    · exact ⟨(hX (lo true) ⟨le_rfl,hWidth.le⟩).2,(hX (hi true) ⟨hWidth.le,le_rfl⟩).2⟩
  refine ⟨lo,hi,ff,hWidth',?_,hLo,hHi,hX,hY,?_,?_⟩
  · rw [hMid]
    exact ⟨(dysonPaddedRank ix).monotone (hRanks true).1.le,(dysonPaddedRank ix).monotone (hRanks true).2.1.le⟩
  · intro b
    have hL : lo' = dysonPaddedRank (center b) (lo b) := by cases b <;> first | exact hLo | rfl
    have hH : hi' = dysonPaddedRank (center b) (hi b) := by cases b <;> first | exact hHi | rfl
    have hAbsL : |F b (lo':ℝ)| ≤ κ*(G/16) := by
      change |dysonPaddedLabel (center b) (ff b) (lo':ℝ)| ≤ _
      rw [hL,dysonPaddedLabel_apply_embedded,abs_mul,abs_of_pos hκ]
      exact mul_le_mul_of_nonneg_left (hApprox b).1 hκ.le
    have hAbsH : |F b (hi':ℝ)| ≤ κ*(G/16) := by
      change |dysonPaddedLabel (center b) (ff b) (hi':ℝ)| ≤ _
      rw [hH,dysonPaddedLabel_apply_embedded,abs_mul,abs_of_pos hκ]
      exact mul_le_mul_of_nonneg_left (hApprox b).2 hκ.le
    have hE := hEnd' b
    refine ⟨continuous_dysonPaddedLabel (center b) (hF b).1,(by simpa only [hMid₀] using hE.1),hE.2.1,hE.2.2,?_⟩
    intro x hx
    have hl := (hPure b).monotoneOn (left_mem_Icc.2 hI) hx hx.1
    have hh := (hPure b).monotoneOn hx (right_mem_Icc.2 hI) hx.2
    have he : κ*G/16 = κ*(G/16) := by ring
    rw [he]
    exact abs_le.2 ⟨(abs_le.1 hAbsL).1.trans hl,hh.trans (abs_le.1 hAbsH).2⟩
  · intro α hα Ψ
    have h := hProfile α hα
    exact ⟨h.1,h.2.1,h.2.2.2.1,(by simpa only [hMid₀] using h.2.2.2.2),h.2.2.1⟩

end LevyProbe
