module

public import Gaussian.DysonPaddedChartProfile
public import Gaussian.DysonPaddedCentralNormalization

/-! Native signed label charts in the common compressed Appendix C coordinates.
Equation, section and appendix numbers refer to LSY v4. -/

@[expose] public section

noncomputable section

open Set

namespace LevyProbe

/-- Keep the signed displacement from the native center while changing
to the common padded label and compressing the actual energy. -/
def dysonPaddedLabel {n : ℕ} (c : Fin (n+1)) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  dysonPaddedEnergyScale n*f (u-(n:ℝ)+(c:ℝ))

theorem dysonPaddedLabel_apply_embedded {n : ℕ} (c i : Fin (n+1)) (f : ℝ → ℝ) :
    dysonPaddedLabel c f (dysonPaddedRank c i:ℝ) = dysonPaddedEnergyScale n*f i := by
  have hShift : ((n-c.val:ℕ):ℝ) = (n:ℝ)-(c:ℝ) := Nat.cast_sub (by have := c.isLt; omega)
  have h := dysonPaddedRank_real_sub c i
  rw [hShift] at h
  unfold dysonPaddedLabel
  rw [show (dysonPaddedRank c i:ℝ)-(n:ℝ)+(c:ℝ) = (i:ℝ) by linarith only [h]]

theorem continuous_dysonPaddedLabel {n : ℕ} (c : Fin (n+1)) {f : ℝ → ℝ}
    (hf : Continuous f) : Continuous (dysonPaddedLabel c f) :=
  (hf.comp ((continuous_id.sub continuous_const).add continuous_const)).const_mul _

/-- The compressed pure charts share both rank endpoints. Their endpoint
energy inequalities and center identities hold in the enlarged system. -/
theorem dysonPaddedLabel_endpoints {n : ℕ}
    (center lo hi : Bool → Fin (n+1)) (f : Bool → ℝ → ℝ)
    (hLo : dysonPaddedRank (center true) (lo true) = dysonPaddedRank (center false) (lo false))
    (hHi : dysonPaddedRank (center true) (hi true) = dysonPaddedRank (center false) (hi false))
    {G a : ℝ} (hCenter : ∀ b, f b (center b:ℝ) = 0)
    (hL : ∀ b, f b (lo b:ℝ) ≤ -(a*G)) (hR : ∀ b, a*G ≤ f b (hi b:ℝ)) :
    let κ := dysonPaddedEnergyScale n
    let L := dysonPaddedRank (center true) (lo true)
    let H := dysonPaddedRank (center true) (hi true)
    ∀ b, dysonPaddedLabel (center b) (f b) (n:ℝ) = 0 ∧
      dysonPaddedLabel (center b) (f b) L ≤ -(a*(κ*G)) ∧
      a*(κ*G) ≤ dysonPaddedLabel (center b) (f b) H := by
  intro κ L H b
  have hκ := dysonPaddedEnergyScale_pos n
  have hMid : (dysonPaddedRank (center b) (center b):ℝ) = (n:ℝ) := by rw [dysonPaddedRank_center]
  have hL' : L = dysonPaddedRank (center b) (lo b) := by
    cases b
    · exact hLo
    · rfl
  have hH' : H = dysonPaddedRank (center b) (hi b) := by
    cases b
    · exact hHi
    · rfl
  refine ⟨?_,?_,?_⟩
  · rw [← hMid,dysonPaddedLabel_apply_embedded,hCenter,mul_zero]
  · rw [hL',dysonPaddedLabel_apply_embedded]
    exact (mul_le_mul_of_nonneg_left (hL b) hκ.le).trans_eq (by ring)
  · rw [hH',dysonPaddedLabel_apply_embedded]
    exact (le_of_eq (by ring : a*(κ*G)=κ*(a*G))).trans (mul_le_mul_of_nonneg_left (hR b) hκ.le)

/-- The exact paired affine chart is the compression of the native affine
chart at every parameter. In particular all first three derivatives, the
uniform Lipschitz bound, and the matched density use the enlarged clock. -/
theorem dysonPaddedLabel_affine_profile {n : ℕ}
    (center : Bool → Fin (n+1)) {lo hi : Fin (n+1)} (f : Bool → ℝ → ℝ)
    {α t₀ c C B₁ B₂ L ρ : ℝ} (ht₀ : 0 < t₀)
    (hf : ∀ b, Continuous (f b)) :
    let iX := center true
    let iY := center false
    let N := ((n+1:ℕ):ℝ)
    let M := ((2*n+1:ℕ):ℝ)
    let κ := dysonPaddedEnergyScale n
    let g (v : ℝ) := f false (v-(iX:ℝ)+(iY:ℝ))
    let ψ := affineSpectralPosition g (fun v => f true v-g v) α
    let X := dysonPaddedLabel iX (f true)
    let Y := dysonPaddedLabel iY (f false)
    let Ψ := affineSpectralPosition Y (fun v => X v-Y v) α
    let lo' := (dysonPaddedRank iX lo:ℝ)
    let hi' := (dysonPaddedRank iX hi:ℝ)
    let regular (F : ℝ → ℝ) (m t v : ℝ) :=
      DifferentiableAt ℝ F v ∧ DifferentiableAt ℝ (deriv F) v ∧
      DifferentiableAt ℝ (deriv (deriv F)) v ∧
      deriv F v ∈ Icc (c/m) (C/m) ∧
      |deriv (deriv F) v| ≤ B₁/(m^2*t) ∧
      |deriv (deriv (deriv F)) v| ≤ B₂/(m^3*t^2)
    StrictMonoOn ψ (Icc (lo:ℝ) (hi:ℝ)) →
    HasDerivAt ψ (N*ρ)⁻¹ (iX:ℝ) →
    (∀ v ∈ Ioo (lo:ℝ) (hi:ℝ), regular ψ N t₀ v) →
    (∀ u ∈ Icc (lo:ℝ) (hi:ℝ), ∀ v ∈ Icc (lo:ℝ) (hi:ℝ),
      |ψ u-ψ v| ≤ (L/N)*|u-v|) →
    Continuous Ψ ∧ StrictMonoOn Ψ (Icc lo' hi') ∧
    (∀ v ∈ Ioo lo' hi', regular Ψ M (κ*t₀) v) ∧
    (∀ u ∈ Icc lo' hi', ∀ v ∈ Icc lo' hi', |Ψ u-Ψ v| ≤ (L/M)*|u-v|) ∧
    deriv Ψ (n:ℝ) = (M*ρ)⁻¹ := by
  intro iX iY N M κ g ψ X Y Ψ lo' hi' regular hStrict hMatch hReg hLip
  let shift := ((n-iX.val:ℕ):ℝ)
  let τ (u : ℝ) := u-shift
  have hShift : shift = (n:ℝ)-(iX:ℝ) :=
    Nat.cast_sub (by have := iX.isLt; omega)
  have hEq : Ψ = fun u => κ*(ψ (τ u)-0) := by
    funext u
    dsimp [Ψ,ψ,X,Y,g,dysonPaddedLabel,affineSpectralPosition,τ]
    rw [hShift,show u-((n:ℝ)-(iX:ℝ)) = u-(n:ℝ)+(iX:ℝ) by ring,
      show u-(n:ℝ)+(iX:ℝ)-(iX:ℝ)+(iY:ℝ) = u-(n:ℝ)+(iY:ℝ) by ring]
    ring
  have hC : Continuous Ψ := (continuous_dysonPaddedLabel iY (hf false)).add
    (continuous_const.mul ((continuous_dysonPaddedLabel iX (hf true)).sub
      (continuous_dysonPaddedLabel iY (hf false))))
  have hL : τ lo' = lo := dysonPaddedRank_real_sub iX lo
  have hH : τ hi' = hi := dysonPaddedRank_real_sub iX hi
  have hT : MapsTo τ (Icc lo' hi') (Icc (lo:ℝ) (hi:ℝ)) := by
    intro v hv
    rw [← hL,← hH]
    exact ⟨sub_le_sub_right hv.1 _,sub_le_sub_right hv.2 _⟩
  have hS : StrictMonoOn Ψ (Icc lo' hi') := by
    rw [hEq]
    intro u hu v hv hlt
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hStrict (hT hu) (hT hv)
      (sub_lt_sub_right hlt _)) 0) (dysonPaddedEnergyScale_pos n)
  have hB := dysonPaddedChart_profile (E:=0) iX ht₀ hMatch hReg hLip
  refine ⟨hC,hS,?_,?_,?_⟩
  · rw [hEq]
    exact hB.1
  · rw [hEq]
    exact hB.2.1
  · have hMid : (dysonPaddedRank iX iX:ℝ) = (n:ℝ) := by rw [dysonPaddedRank_center]
    rw [hEq,← hMid]
    exact hB.2.2

end LevyProbe
