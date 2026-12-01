module

public import Gaussian.ShortRangeActualEndpointClock
public import Gaussian.ShortRangeEndpointParameters
public import Gaussian.ShortRangeEndpointNativePower
public import Gaussian.ShortRangeEndpointDensityBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true pointwise homogenization loss after the common long comparison average. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set MeasureTheory
open scoped NNReal BigOperators

namespace LevyProbe

/-- The actual masked kernel near the source has the prescribed
inverse-power loss from the original smoothing choices, given the
common long squared average and the actual upper kernel envelope.
The continuum reference is evaluated at the fixed (t₁) clock. -/
theorem abs_shortRange_actual_endpoint_le_native_power_of_average
    {Ω : Type*} {n : ℕ} {last : ℝ} (path : Ω → ShortRangeParticlePath n 0 last) (ω : Ω)
    (hDistinct : path ω ∈ shortRangeDistinctParticlePaths n 0 last)
    (position : ℝ → Ω → Fin n → ℝ)
    (hPosition : ∀ t : Icc (0:ℝ) last, position t.val ω = path ω t)
    (left right ell : ℕ) (row source : Fin n) (origin : ℝ)
    {density cutoff : ℝ≥0} (hDensity : 0 < density) (hCutoff : 0 < cutoff)
    {ρlo : ℝ} (hρlo : 0 < ρlo) (hDensityLo : ρlo ≤ (density:ℝ))
    {ω₁ ε₂ δ η K R peak tail longPeak avgConstant power T : ℝ}
    (hN : 1 < (n:ℝ)) (hε₂ : 0 < ε₂) (hε₂₁ : ε₂ < ω₁) (hSize : 6 ≤ (n:ℝ)^ε₂)
    (hη : 0 ≤ η) (hGrowth : 17*η ≤ ε₂/4) (hδ : 2*ε₂ ≤ δ) (hK : 1 ≤ K)
    (hR : 0 ≤ R) (hRguard : 2*R ≤ (n:ℝ)^(ε₂/2))
    (hPeak : 0 ≤ peak) (hTail : 0 ≤ tail) (hLong : 0 ≤ longPeak)
    (hAvg : 0 ≤ avgConstant) (hPower : 0 ≤ power) (hPowerSize : power ≤ 21*(n:ℝ)^(-δ)) :
    let N := (n:ℝ)
    let G := N^η
    let t₁ := N^(ω₁-1)
    let t₂ := N^(-ε₂)*t₁
    let radius := ⌈N^(ω₁-ε₂/2)⌉₊
    let U := shortRangeRatePathKernel (shortRangeParticleRatePath left right ell N⁻¹ (path ω))
    let mesh := (N*(density:ℝ))⁻¹
    let meshConstant := ρlo⁻¹
    let grid := flatParticleGrid (n := n) origin mesh
    let C := (truncatedCauchyTimeDerivativeConstant density +
      6*Real.exp (2*(density:ℝ)*(Real.pi+1))*Real.pi⁻¹)/(Real.pi*(density:ℝ))^2
    let Cclock := ((density:ℝ)/Real.pi)*
      (36*Real.exp (2*(Real.pi+1))+(8*Real.pi+2)*Real.exp 2)/(Real.pi*(density:ℝ))^2
    let referencePeak := 6*meshConstant*Real.exp (2*(Real.pi+1))/(Real.pi^2*ρlo)
    let ζ (t : ℝ) (i j : Fin n) := mesh*truncatedCauchyLebesgueDensity (Real.toNNReal t) density cutoff (grid i-grid j)
    let C₁ := 10*Real.pi*Real.sqrt 2*K^2
    let C₂ := 8*K^2*(1+K)+8*K^2
    T ∈ Icc (t₁-t₂) (t₁+t₂) → 2*t₁ ≤ last →
    t₁+t₂ ≤ (cutoff:ℝ) → (density:ℝ)*(t₁+t₂) ≤ (cutoff:ℝ) →
    meshConstant ≤ K → C ≤ K → Cclock ≤ K → tail ≤ K →
    R ≤ G^3 → peak ≤ K*G^2 → avgConstant ≤ K^2*G^18 →
    2*longPeak+referencePeak ≤ K*G^2 →
    (∀ u ∈ Icc (T-2*t₂) (T-t₂), ∀ j, U u T row j ≤ peak/(N*(T-u))) →
    (∀ u ∈ Icc (T-2*t₂) (T-t₂), ∀ j, R*(N*(T-u)) < (Nat.dist row.val j.val:ℝ) →
      U u T row j ≤ tail*(N*(T-u))/(Nat.dist row.val j.val:ℝ)^2) →
    (∀ j ∈ shortRangeIndexBlock row radius, (∫ u in (t₁/2)..(2*t₁), (U 0 u j source-ζ u j source)^2) /
      (2*t₁-t₁/2) ≤ avgConstant*power/(N*t₁)^2) →
    (∀ u ∈ Icc (t₁/2) (2*t₁), ∀ j, U 0 u j source ≤ longPeak/(N*u)) →
    |U 0 T row source-ζ t₁ row source| ≤ (C₁*Real.sqrt 21+C₂)*N^(-ε₂/4)/(N*t₁) := by
  intro N G t₁ t₂ radius U mesh meshConstant grid C Cclock referencePeak ζ C₁ C₂
    hWindow hLast hCutoffT hClock hMeshK hCK hClockK hTailK hRK hPeakK hAvgK hFarK hUpeak hUtail hAverage hLongPeak
  have hN₀ : 0 < N := zero_lt_one.trans hN
  have hScale : 0 ≤ N⁻¹ := inv_nonneg.mpr hN₀.le
  have h₁ : 0 < t₁ := Real.rpow_pos_of_pos hN₀ _
  have hρ : 0 < (density:ℝ) := hDensity
  have hMesh : 0 ≤ mesh := by unfold mesh; positivity
  have hMeshC : 0 ≤ meshConstant := inv_nonneg.mpr hρlo.le
  have hMeshN : mesh ≤ meshConstant/N := by
    change (N*(density:ℝ))⁻¹ ≤ ρlo⁻¹/N
    rw [mul_inv, mul_comm N⁻¹,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ((inv_le_inv₀ hρ hρlo).mpr hDensityLo) hN₀.le
  obtain ⟨h₂,h₂₁,hN₂,hRadius,hGuard,hNear,hTailRadius,hSub⟩ :=
    shortRange_endpoint_time_and_radius_guards hN hε₂ hε₂₁ hSize hRguard
  have hRoot : Real.sqrt (t₂/t₁) = N^(-ε₂/2) := by
    unfold t₂
    rw [mul_div_cancel_right₀ _ h₁.ne',Real.sqrt_eq_rpow,← Real.rpow_mul hN₀.le]
    congr 1
    ring
  have hRefC : 0 ≤ referencePeak := by unfold referencePeak; positivity
  have hTlo : t₁/2 ≤ T := by linarith only [hWindow.1,h₂₁,h₁]
  have hTcl : (density:ℝ)*T ≤ (cutoff:ℝ) :=
    (mul_le_mul_of_nonneg_left hWindow.2 hρ.le).trans hClock
  have hRef := abs_shortRange_endpoint_profile_le_inverse_clock hN₀ h₁ hTlo hMesh hMeshC hMeshN
    hρlo hDensityLo hCutoff hTcl (grid row-grid source)
  have hKernel : ShortRangeKernelOn
      (fun t => shortRangeIndexRate left right ell N⁻¹ (position t ω)) 0 last U :=
    shortRangeParticleKernel_spec left right ell N⁻¹ hDistinct (fun t => position t ω) hPosition
  have hM (u : ℝ) (hu : u ∈ Icc (T-2*t₂) (T-t₂)) (j : Fin n) (_ : j ∈ Finset.univ \ shortRangeIndexBlock row radius) :
      |U 0 u j source| ≤ 2*longPeak/(N*t₁) := by
    have hDate : u ∈ Icc (t₁/2) (2*t₁) := Icc_subset_Icc (hSub T hWindow).1 (hSub T hWindow).2 hu
    have huFull : u ∈ Icc (0:ℝ) last := ⟨(half_pos h₁).le.trans hDate.1,hDate.2.trans hLast⟩
    rw [abs_of_nonneg (hKernel.nonneg
      (fun u _ => shortRangeIndexRate_comm left right ell N⁻¹ (position u ω))
      (fun u _ => shortRangeIndexRate_nonneg left right ell hScale (position u ω))
      ⟨le_rfl,huFull.1.trans huFull.2⟩ huFull j source)]
    refine (hLongPeak u hDate j).trans ((div_le_div_of_nonneg_left hLong (by positivity : 0 < N*(t₁/2))
      (mul_le_mul_of_nonneg_left hDate.1 hN₀.le)).trans_eq ?_)
    field_simp [hN₀.ne',h₁.ne']
  have hFarSize : (2*longPeak/(N*t₁))+(referencePeak/(N*t₁)) ≤ (2*longPeak+referencePeak)/(N*t₁) := by rw [add_div]
  have hEndpoint := abs_shortRangeActualKernel_entry_sub_reference_le_of_average
    path position left right ell hScale ω hDistinct hPosition row source hRadius origin hMesh hN₀ hMeshC hMeshN
    hDensity hCutoff h₁ h₂ h₂₁ hWindow hLast hCutoffT hClock hR hPeak hTail hPower hAvg hGuard
    (by rw [hRoot]; simpa only [mul_assoc] using hNear)
    (by rw [hRoot]; exact hTailRadius) (by positivity) (by positivity) (by positivity) hFarSize
    hUpeak hUtail hAverage hM hRef
  have hC : 0 ≤ C := by unfold C truncatedCauchyTimeDerivativeConstant; positivity
  have hCc : 0 ≤ Cclock := by unfold Cclock; positivity
  exact hEndpoint.trans (shortRange_endpoint_native_power hN hη hGrowth hδ hK hMeshC hC hCc hTail
    (by positivity) hMeshK hCK hClockK hTailK hPowerSize hN₂ hRK hPeakK hAvgK hFarK)

end LevyProbe
