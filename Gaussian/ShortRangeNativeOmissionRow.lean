module

public import Gaussian.ShortRangeOmittedBulkGeometry
public import Gaussian.ShortRangeCanonicalCenterVelocity

/-! The native finite row uses the source rigidity, slope, and trace windows. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace LevyProbe

/-- The sharp omitted-force row bound uses the actual classical spacing,
the full original trace window and the two physical real rates. The
distance from the far cells is a consequence of the wide rank band. -/
theorem abs_shortRange_nativeOmissionRow_le
    {n left right k : ℕ} (hn : 0 < n) (hk : 0 < k) (v γ : Fin n → ℝ)
    (hVmono : Monotone v) (hΓ : Monotone γ) (a b origin i : Fin n)
    (hOriginL : a ≤ origin) (hOriginR : origin ≤ b)
    (hi : i.val ∈ Icc left right)
    (hLeft : a.val+k+1 ≤ i.val) (hRight : i.val+k ≤ b.val)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p G C Cgap R c D V P Ebulk rho T τ stab ρ₀ ωℓ ωA ω₀ δ L err traceLeft traceRight ηlow ηhigh : ℝ}
    (hω : ωℓ ≤ ωA) (hω₀ : 0 ≤ ω₀) (hδ : 0 ≤ δ)
    (hG : 0 < G) (hrho : 0 < rho) (hC : 1 ≤ C) (hCgap : 0 < Cgap)
    (hR : 1 ≤ R) (hc : 0 < c) (hV : 0 ≤ V) (hC₁ : V+1 ≤ C) (hC₂ : D ≤ C)
    (hP : 0 ≤ P) (hStab : 0 < stab) (hτ : τ ∈ Ioc (0:ℝ) T) (hL : 0 < L) (m₀ : ℝ) :
    let N := (n:ℝ)
    let t₀ := N^ω₀/N
    let ν := freeSpectralMeasureLaw μ τ
    let η := Real.sqrt (G/N)
    let q := (Nat.dist i.val origin.val:ℝ)
    let E := v i
    let m := (freeSpectralMeasureStieltjes μ τ ((γ i):ℂ)).re
    let J := shortRangeIndexNeighbors (n:=n) left right k
    let st (e y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
    CanonicalMixedBulkWindow μ Ebulk rho T t₀ c D stab V P ρ₀ →
    (k:ℝ) ≤ N^ωℓ → q ≤ N^ωA →
    t₀ ≤ N^(-δ)*G^2 → N^ωℓ/(C*N) ≤ L → R/N ≤ L/2 →
    err ≤ rho → err+(C/N)*q ≤ G → err+C/N ≤ R/N → 2*L ≤ (k:ℝ)/(N*Cgap) →
    (N*Cgap)*(3*G) ≤ (Nat.dist a.val origin.val:ℝ) →
    (N*Cgap)*(3*G) ≤ (Nat.dist b.val origin.val:ℝ) →
    traceLeft ≤ Ebulk-2*rho → Ebulk+2*rho ≤ traceRight →
    (∀ j : Fin n, a ≤ j → j ≤ b → γ j ∈ Icc (Ebulk-rho) (Ebulk+rho)) →
    ηlow ≤ η → η ≤ G → G ≤ ηhigh → R ≤ N*η →
    (∀ j : Fin n, a ≤ j → j ≤ b → ν.real (Iic (γ j)) = ((j.val:ℝ)+p)/N) →
    (∀ j : Fin n, a ≤ j → j ≤ b → |v j-γ j| ≤ err) →
    (∀ j j' : Fin n, a ≤ j → j ≤ b → a ≤ j' → j' ≤ b →
      |γ j-γ j'| ≤ (C/N)*(Nat.dist j.val j'.val:ℝ)) →
    (∀ j j' : Fin n, a ≤ j → j ≤ b → a ≤ j' → j' ≤ b →
      (Nat.dist j.val j'.val:ℝ) ≤ (N*Cgap)*|γ j-γ j'|) →
    (∀ e ∈ Icc traceLeft traceRight, ∀ y ∈ Icc ηlow ηhigh,
      ‖stieltjesVector v (st e y)-freeSpectralMeasureStieltjes μ τ (st e y)‖ ≤ R/(N*y)) →
    |m₀-m| ≤ (P/(stab*t₀))*|γ origin-γ i| →
    |N⁻¹*∑ j ∈ Finset.univ \ J i, (v i-v j)⁻¹+m₀| ≤
      (9*C^2+6*C+1+(P*C/stab)+2*(P/(stab*Real.pi))*(1+C/c)/c)*R*
        (N^ωA/N^ω₀+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹) := by
  intro N t₀ ν η q E m J st hBulk hkℓ hq hTime hScale hSmall hErr hNear hErrR hCut
    hFarA hFarB hTraceLeft hTraceRight hPositions hηlow hηG hGhigh hRη
    hCDF hRigid hUpper hLower hTrace hRate
  have haI : a ≤ i := by change a.val ≤ i.val; omega
  have hiB : i ≤ b := by change i.val ≤ b.val; omega
  have hN : 0 < N := by change (0:ℝ) < n; exact_mod_cast hn
  have ht₀ : 0 < t₀ := div_pos (Real.rpow_pos_of_pos hN _) hN
  have hVerr := hRigid i haI hiB
  have hSpacing := hUpper i origin haI hiB hOriginL hOriginR
  have hNearV : |E-γ origin| ≤ G := calc
    _ = |(v i-γ i)+(γ i-γ origin)| := by congr 1; ring
    _ ≤ |v i-γ i|+|γ i-γ origin| := abs_add_le _ _
    _ ≤ err+(C/N)*q := add_le_add hVerr hSpacing
    _ ≤ G := hNear
  obtain ⟨hFarL,hFarR⟩ := shortRange_omitted_far_anchors_from_classical_spacing
    γ hΓ a origin b hOriginL hOriginR hN hCgap hNearV hFarA hFarB
    (hLower a origin le_rfl (hOriginL.trans hOriginR) hOriginL hOriginR)
    (hLower b origin (hOriginL.trans hOriginR) le_rfl hOriginL hOriginR)
  obtain ⟨hBulkE,hTraceE⟩ := shortRange_native_rigid_energy_mem (hPositions i haI hiB)
    hVerr hErr hTraceLeft hTraceRight
  have hRate' : |m₀-m| ≤ (P*C/stab)*(q/(N*t₀)) := by
    apply abs_shortRange_classicalRate_sub_le_rank hP hStab hN ht₀ hRate
    rw [abs_sub_comm]
    exact hSpacing
  have hRank (j : Fin n) (hj : a ≤ j) (hj' : j ≤ b) :
      γ j ∈ Ioo (Ebulk-2*rho) (Ebulk+2*rho) := by
    obtain ⟨hJ₀,hJ₁⟩ := hPositions j hj hj'
    exact ⟨by linarith only [hJ₀,hrho],by linarith only [hJ₁,hrho]⟩
  have hErrG : err ≤ G := by
    have hC₀ : 0 < C := zero_lt_one.trans_le hC
    have hq₀ : 0 ≤ q := by dsimp only [q]; positivity
    have hTerm := mul_nonneg (div_nonneg hC₀.le hN.le) hq₀
    linarith only [hNear,hTerm]
  exact abs_shortRange_canonicalOmittedForce_le hn hk v γ hVmono hΓ a b i hi hLeft hRight μ
    hω hω₀ hδ hG hC hCgap hR hc hV hC₁ hC₂ hP hStab hτ (by positivity) hL m₀ hBulk
    hkℓ hq hTime hScale hSmall hErrG hErrR hCut hFarL hFarR hRank hBulkE hηG hRη
    hCDF hRigid hUpper hLower (fun y hy => hTrace E hTraceE y ⟨hηlow.trans hy.1,hy.2.trans hGhigh⟩) hRate'

end LevyProbe
