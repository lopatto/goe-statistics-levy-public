module

public import Gaussian.ShortRangeNativeOmissionRow
public import Gaussian.ShortRangeNativeCoreGeometry

/-! Apply the sharp omitted-force estimate on the original native core. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace LevyProbe

/-- The original full path, its canonical compact frame and its trace
rectangle give the omission bound on every omitted force row and every
positive time in the physical window. The two far anchors are the
endpoints of the same measured wide interval. -/
theorem shortRange_native_omissionWindows
    {n k core cut K : ℕ} (hn : 0 < n) (hk : 0 < k)
    (origin il iu : Fin n) (hil : il.val = origin.val-K) (hiu : iu.val = origin.val+K)
    (hK : K ≤ origin.val) (hCore : core+k+1 ≤ cut) (hCut : cut+k ≤ K)
    {T : ℝ} (Z Γ : DysonWindowPath n T) (hZ : ∀ t, Monotone (Z t)) (hΓ : ∀ t, Monotone (Γ t))
    (rate : Fin n → C(Icc (0:ℝ) T,ℝ)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p G C Cgap R c D V P Ebulk ρ b ρ₀ ωℓ ωA ω δ L err traceLeft traceRight low high : ℝ}
    (hω : ωℓ ≤ ωA) (hω₀ : 0 ≤ ω) (hδ : 0 ≤ δ) (hG : 0 < G)
    (hρ : 0 < ρ) (hC : 1 ≤ C) (hGap : 0 < Cgap) (hR : 1 ≤ R)
    (hc : 0 < c) (hV : 0 ≤ V) (hC₁ : V+1 ≤ C) (hC₂ : D ≤ C)
    (hP : 0 ≤ P) (hb : 0 < b) (hL : 0 < L) :
    let N := (n:ℝ)
    let t₀ := N^ω/N
    let η := Real.sqrt (G/N)
    let J := shortRangeIndexNeighbors (n:=n) (origin.val-cut) (origin.val+cut) k
    let ext := Finset.univ.filter (fun i : Fin n => core < Nat.dist i.val origin.val)
    let coeff := 9*C^2+6*C+1+(P*C/b)+2*(P/(b*Real.pi))*(1+C/c)/c
    let bound := coeff*R*(N^ωA/N^ω+(N^ωℓ)⁻¹+(Real.sqrt (N*G))⁻¹)
    let st (e y : ℝ) := (e:ℂ)+(y:ℂ)*Complex.I
    CanonicalMixedBulkWindow μ Ebulk ρ T t₀ c D b V P ρ₀ →
    (k:ℝ) ≤ N^ωℓ → (core:ℝ) ≤ N^ωA →
    t₀ ≤ N^(-δ)*G^2 → N^ωℓ/(C*N) ≤ L → R/N ≤ L/2 →
    err ≤ ρ → err+(C/N)*N^ωA ≤ G → err+C/N ≤ R/N → 2*L ≤ (k:ℝ)/(N*Cgap) →
    (N*Cgap)*(3*G) ≤ (K:ℝ) →
    traceLeft ≤ Ebulk-2*ρ → Ebulk+2*ρ ≤ traceRight → low ≤ η → η ≤ G → G ≤ high → R ≤ N*η →
    (∀ t : Icc (0:ℝ) T, ∀ i ∈ Icc il iu, Γ t i ∈ Icc (Ebulk-ρ) (Ebulk+ρ) ∧
      (freeSpectralMeasureLaw μ t.val).real (Iic (Γ t i)) = ((i.val:ℝ)+p)/N ∧
      |Z t i-Γ t i| ≤ err) →
    (∀ t : Icc (0:ℝ) T, ∀ i ∈ Icc il iu, ∀ j ∈ Icc il iu,
      |Γ t i-Γ t j| ≤ (C/N)*(Nat.dist i.val j.val:ℝ) ∧
      (Nat.dist i.val j.val:ℝ) ≤ (N*Cgap)*|Γ t i-Γ t j|) →
    (∀ t : Icc (0:ℝ) T, 0 < t.val → ∀ j : Fin n,
      rate j t = (freeSpectralMeasureStieltjes μ t.val ((Γ t j):ℂ)).re ∧
      |rate origin t-rate j t| ≤ (P/(b*t₀))*|Γ t origin-Γ t j|) →
    (∀ t : Icc (0:ℝ) T, ∀ e ∈ Icc traceLeft traceRight, ∀ y ∈ Icc low high,
      ‖stieltjesVector (Z t) (st e y)-freeSpectralMeasureStieltjes μ t.val (st e y)‖ ≤ R/(N*y)) →
    0 ≤ bound ∧ ∀ t : Icc (0:ℝ) T, 0 < t.val → ∀ i : Fin n, i ∉ ext →
      |N⁻¹*∑ j ∈ Finset.univ \ J i, (Z t i-Z t j)⁻¹+rate origin t| ≤ bound := by
  intro N t₀ η J ext coeff bound st hBulk hkPow hCorePow hTime hLMin hSmall
    hErr hNear hErrR hLMax hFar hTraceL hTraceR hLow hηG hHigh hRη hGeom hSpace hRate hTrace
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hIu : origin.val+K < n := hiu ▸ iu.isLt
  obtain ⟨_,_,_,_,hCoreGeom⟩ := shortRange_native_coreGeometry origin hK hIu hCore hCut
  have hOriginL : il ≤ origin := by change il.val ≤ origin.val; omega
  have hOriginR : origin ≤ iu := by change origin.val ≤ iu.val; omega
  have hFarL : (N*Cgap)*(3*G) ≤ (Nat.dist il.val origin.val:ℝ) := by
    rw [hil,Nat.dist_eq_sub_of_le (Nat.sub_le ..),Nat.sub_sub_self hK]
    exact hFar
  have hFarR : (N*Cgap)*(3*G) ≤ (Nat.dist iu.val origin.val:ℝ) := by
    rw [hiu,Nat.dist_eq_sub_of_le_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact hFar
  have hBound : 0 ≤ bound := by dsimp only [bound,coeff]; positivity
  refine ⟨hBound,?_⟩
  intro t ht i hi
  have hDist : Nat.dist i.val origin.val ≤ core := by
    simpa only [ext,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] using hi
  have hDistR : (Nat.dist i.val origin.val:ℝ) ≤ N^ωA :=
    (Nat.cast_le.mpr hDist).trans hCorePow
  obtain ⟨hiCore,hIleft,hIright⟩ := hCoreGeom i hDist
  have hEndsL : il.val+k+1 ≤ i.val := by rwa [hil]
  have hEndsR : i.val+k ≤ iu.val := by rwa [hiu]
  have hNear' : err+(C/N)*(Nat.dist i.val origin.val:ℝ) ≤ G :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDistR (div_nonneg hC₀ hN.le))).trans hNear
  have hRate' : |rate origin t-(freeSpectralMeasureStieltjes μ t.val ((Γ t i):ℂ)).re| ≤
      (P/(b*t₀))*|Γ t origin-Γ t i| := by
    rw [← (hRate t ht i).1]
    exact (hRate t ht i).2
  exact abs_shortRange_nativeOmissionRow_le hn hk (Z t) (Γ t) (hZ t) (hΓ t) il iu origin i
    hOriginL hOriginR hiCore hEndsL hEndsR μ hω hω₀ hδ hG hρ hC hGap hR hc hV hC₁ hC₂
    hP hb ⟨ht,t.property.2⟩ hL (rate origin t) hBulk hkPow hDistR hTime hLMin hSmall hErr
    hNear' hErrR hLMax hFarL hFarR hTraceL hTraceR
    (fun j hj hj' => (hGeom t j ⟨hj,hj'⟩).1) hLow hηG hHigh hRη
    (fun j hj hj' => (hGeom t j ⟨hj,hj'⟩).2.1)
    (fun j hj hj' => (hGeom t j ⟨hj,hj'⟩).2.2)
    (fun j j' hj hj₁ hj' hj₁' => (hSpace t j ⟨hj,hj₁⟩ j' ⟨hj',hj₁'⟩).1)
    (fun j j' hj hj₁ hj' hj₁' => (hSpace t j ⟨hj,hj₁⟩ j' ⟨hj',hj₁'⟩).2)
    (hTrace t) hRate'

end LevyProbe
