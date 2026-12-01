module

public import Gaussian.ShortRangeOmittedNativeProfile
public import Gaussian.ShortRangeOmittedImaginaryControl
public import Gaussian.CanonicalMixedBulkDensityMeasure
public import Gaussian.CanonicalMixedBulkPoisson

/-! The sharp native omitted force using the actual true free-convolution bulk.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace LevyProbe

/-- The true mixed-law bulk supplies the density, both Poisson bounds,
all local atoms and the boundary value needed in (3.61). Apart from the
original rank geometry, only the empirical A.7 trace estimate and the
difference of the two physical rates enter. -/
theorem abs_shortRange_canonicalOmittedForce_le
    {n left right k : ℕ} (hn : 0 < n) (hk : 0 < k) (v γ : Fin n → ℝ)
    (hVmono : Monotone v) (hΓ : Monotone γ) (a b i : Fin n)
    (hi : i.val ∈ Icc left right)
    (hLeft : a.val+k+1 ≤ i.val) (hRight : i.val+k ≤ b.val)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p G C Cgap R c D V P Ebulk bulkRadius T τ stability ρ₀ A₃ q ωℓ ωA ω₀ δ L err : ℝ}
    (hω : ωℓ ≤ ωA) (hω₀ : 0 ≤ ω₀) (hδ : 0 ≤ δ)
    (hG : 0 < G) (hC : 1 ≤ C) (hCgap : 0 < Cgap) (hR : 1 ≤ R) (hc : 0 < c)
    (hV : 0 ≤ V) (hC₁ : V+1 ≤ C) (hC₂ : D ≤ C)
    (hP : 0 ≤ P) (hStability : 0 < stability) (hτ : τ ∈ Ioc (0:ℝ) T)
    (hA₃ : 0 ≤ A₃) (hL : 0 < L) (m₀ : ℝ) :
    let N := (n:ℝ)
    let t₀ := N^ω₀/N
    let ν := freeSpectralMeasureLaw μ τ
    let η := Real.sqrt (G/N)
    let E := v i
    let m := (freeSpectralMeasureStieltjes μ τ ((γ i):ℂ)).re
    let J := shortRangeIndexNeighbors (n:=n) left right k
    let st (e y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
    CanonicalMixedBulkWindow μ Ebulk bulkRadius T t₀ c D stability V P ρ₀ →
    (k:ℝ) ≤ N^ωℓ → q ≤ N^ωA →
    t₀ ≤ N^(-δ)*G^2 → N^ωℓ/(C*N) ≤ L → R/N ≤ L/2 →
    err ≤ G → err+C/N ≤ R/N → 2*L ≤ (k:ℝ)/(N*Cgap) →
    γ a+2*G ≤ E → E ≤ γ b-2*G →
    (∀ j : Fin n, a ≤ j → j ≤ b → γ j ∈ Ioo (Ebulk-2*bulkRadius) (Ebulk+2*bulkRadius)) →
    |E-Ebulk| ≤ 2*bulkRadius → η ≤ G → R ≤ N*η →
    (∀ j : Fin n, a ≤ j → j ≤ b → ν.real (Iic (γ j)) = ((j.val:ℝ)+p)/N) →
    (∀ j : Fin n, a ≤ j → j ≤ b → |v j-γ j| ≤ err) →
    (∀ j j' : Fin n, a ≤ j → j ≤ b → a ≤ j' → j' ≤ b →
      |γ j-γ j'| ≤ (C/N)*(Nat.dist j.val j'.val:ℝ)) →
    (∀ j j' : Fin n, a ≤ j → j ≤ b → a ≤ j' → j' ≤ b →
      (Nat.dist j.val j'.val:ℝ) ≤ (N*Cgap)*|γ j-γ j'|) →
    (∀ y ∈ Icc η G,
      ‖stieltjesVector v (st E y)-freeSpectralMeasureStieltjes μ τ (st E y)‖ ≤ R/(N*y)) →
    |m₀-m| ≤ A₃*(q/(N*t₀)) →
    |N⁻¹*∑ j ∈ Finset.univ \ J i, (v i-v j)⁻¹+m₀| ≤
      (9*C^2+6*C+1+A₃+2*(P/(stability*Real.pi))*(1+C/c)/c)*R*
        (N^ωA/N^ω₀+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹) := by
  intro N t₀ ν η E m J st hBulk hkℓ hq hTime hScale hSmall hErrG hErr hCut hELeft hERight
    hRank hEBulk hηG hRη hCDF hRigid hUpper hLower hTrace hRate
  have hN : 0 < N := by change (0:ℝ) < n; exact_mod_cast hn
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos hG hN)
  have hτ' : τ ∈ Icc (0:ℝ) T := Ioc_subset_Icc_self hτ
  let l : Fin n := ⟨i.val-k,(Nat.sub_le _ _).trans_lt i.isLt⟩
  let r : Fin n := ⟨i.val+k,hRight.trans_lt b.isLt⟩
  have haI : a ≤ i := by change a.val ≤ i.val; omega
  have hiB : i ≤ b := by change i.val ≤ b.val; omega
  have hla : a ≤ l := by change a.val ≤ i.val-k; omega
  have hlI : l ≤ i := Nat.sub_le _ _
  have hir : i ≤ r := Nat.le_add_right _ _
  have hrB : r ≤ b := hRight
  have hΓI := hRank i haI hiB
  have hΓL := hRank l hla (hlI.trans hiB)
  have hΓR := hRank r (haI.trans hir) hrB
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (freeSpectralMeasureLaw μ τ))
  obtain ⟨ρ,hρ,hρ₀,hρC,hρValue,hρLip,hAtoms,hRep⟩ :=
    canonicalMixedBulkWindow_local_density_measure μ hc hStability hBulk hτ hΓL hΓR
  have hγρ : γ i ∈ Icc (γ l) (γ r) := ⟨hΓ hlI,hΓ hir⟩
  have hDensity (e : ℝ) (he : e ∈ Icc (γ l) (γ r)) :
      c ≤ ρ e ∧ ρ e ≤ C ∧ |ρ e-ρ (γ i)| ≤ ((P/(stability*Real.pi))/t₀)*|e-γ i| := by
    have h := hρValue e he
    refine ⟨h.2.1,h.2.2.trans hC₂,?_⟩
    have hScale : (P/t₀)/(stability*Real.pi) = (P/(stability*Real.pi))/t₀ := by
      rw [div_div,div_div,mul_comm t₀]
    simpa only [hScale] using hρLip e he (γ i) hγρ
  have hIm {e y : ℝ} (he : |e-Ebulk| ≤ 2*bulkRadius) (hy : 0 < y) :
      (spectralMeasureStieltjes ν (st e y)).im ≤ V := by
    have hz : 0 < (st e y).im := by simpa [st] using hy
    rw [freeSpectralMeasureLaw_stieltjes μ hτ.1.le hz]
    apply canonicalMixedBulkWindow_im_stieltjes_le μ hBulk hτ' hz
    simpa [st] using he
  have hΓBulk : |γ i-Ebulk| ≤ 2*bulkRadius := (abs_le.mpr ⟨by linarith only [hΓI.1],
    by linarith only [hΓI.2]⟩)
  have hLaw (y : ℝ) (hy : y ∈ Icc η G) :
      ‖stieltjesVector v (st E y)-spectralMeasureStieltjes ν (st E y)‖ ≤ R/(N*y) := by
    have hz : 0 < (st E y).im := by simpa [st] using hη.trans_le hy.1
    rw [freeSpectralMeasureLaw_stieltjes μ hτ.1.le hz]
    exact hTrace y hy
  have hEmp (y : ℝ) (hy : y ∈ Icc η G) : (stieltjesVector v (st E y)).im ≤ C := by
    have hY := hη.trans_le hy.1
    have hR' := hRη.trans (mul_le_mul_of_nonneg_left hy.1 hN.le)
    have hn' : 0 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
    have h := stieltjesVector_im_le_of_reference_local_law v ν E hn' hY
      (by simpa only [Fintype.card_fin] using hR')
      (by simpa only [Fintype.card_fin] using hLaw y hy) (hIm hEBulk hY)
    exact h.trans hC₁
  have hBound : Tendsto (fun y : ℝ => (spectralMeasureStieltjes ν (st (γ i) y)).re)
      (𝓝[>] 0) (𝓝 m) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (hBulk.boundary τ hτ (γ i) hΓI)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with y hy
    have hz : 0 < (st (γ i) y).im := by simpa [st] using hy
    change (freeSpectralMeasureStieltjes μ τ (st (γ i) y)).re =
      (spectralMeasureStieltjes ν (st (γ i) y)).re
    rw [freeSpectralMeasureLaw_stieltjes μ hτ.1.le hz]
  have hVC : V ≤ C := (le_add_of_nonneg_right zero_le_one).trans hC₁
  exact abs_shortRange_nativeOmittedForce_le hn hk v γ hVmono hΓ a b i hi hLeft hRight ν
    hω hω₀ hδ hG hC hCgap hR hc (by positivity) hA₃ hL hρ hρ₀ m m₀
    hkℓ hq hTime hScale hSmall hErrG hErr hCut hELeft hERight hCDF (hAtoms _) hRigid hUpper hLower
    (hLaw η ⟨le_rfl,hηG⟩) ((hIm hEBulk hL).trans hVC) ((hIm hΓBulk hL).trans hVC)
    (hEmp G ⟨hηG,le_rfl⟩) ((hIm hEBulk hG).trans hVC)
    (hEmp η ⟨le_rfl,hηG⟩) ((hIm hEBulk hη).trans hVC) hρC hDensity hRep hBound hRate

end LevyProbe
