module

public import Local.SmallLocalAssembly
public import Local.SmallWeightedAngularBranch
public import Limiting.AngularEndpointScalar
public import Limiting.WeightedBetaUpsilonMoment

/-! Scalar calibration and uniform moment bounds for the near-zero law. -/

@[expose] public section

namespace LevyProbe

/-- The exact weighted operator reduces to the scalar moment at the real endpoint. -/
theorem smallLocalEndpointIdentity_exact : SmallLocalEndpointIdentity := by
  intro β r hβ hβ₁ hr hr₁ U hU z hz F hF hPos
  let endpoint : AngularSegment := ⟨1,zero_le_one,le_rfl⟩
  have hDir : normalizedAngularDirection endpoint = (1:ℂ) := by
    apply Complex.ext <;> simp [normalizedAngularDirection,endpoint]
  change angularProfileValueEval endpoint (U z F) =
    (Real.Gamma (1-β):ℂ)*scalarMomentTransform β β z (F.1 endpoint)
  rw [(hU z hz F hF hPos).2 endpoint,hDir]
  exact angularUpsilonTransform_realEndpoint hβ hβ₁ hr hr₁ hz.le F hF hPos

/-- The positive floor bounds the absolute second moment uniformly. -/
theorem smallLocalAbsoluteMomentBound_exact : SmallLocalAbsoluteMomentBound := by
  intro β hβ _ a ha
  obtain ⟨M,hM,h⟩ := exists_norm_angularProfileAbsoluteMomentTransform_le_floor
    hβ (q := 2) (by norm_num) ha
  exact ⟨M,hM,fun z F hz hF => h z hz.le F hF⟩

/-- `estimategzfomega`, `gzfestimate`: the weighted branch and its residual stability. -/
theorem smallLocalAngularBranch_exact {β r : ℝ} (hβ : 0 < β) (hβ₁ : β < 1)
    (hr : 0 < r) (hr₁ : r < 1) : SmallLocalAngularBranch β r hr₁ := by
  obtain ⟨U,hU,hLip,t,ht,ht₁,radius,hR,S,hS,K,hK,L,hL,Ω,hΩ⟩ :=
    exists_smallWeightedAngularBranch hβ hβ₁ hr hr₁
  refine ⟨U,hU,hLip,t,ht,ht₁,radius,hR,S,hS,K,hK,L,hL,Ω,?_⟩
  dsimp only
  intro z hz hzt
  obtain ⟨hGraph,hFix,hNear,hNorm,hFloor,_,hResidual⟩ := hΩ z hz hzt
  exact ⟨hGraph,hFix,hNear,hNorm,hFloor,hResidual⟩

/-- `localsmallalpha3`: the near-zero local law follows from the positive weighted
branch. -/
theorem smallLocal_of_exact_weightedAngularBranch
    (hBranch : ∀ {β r : ℝ}, 0 < β → β < 1 → 0 < r → ∀ hr : r < 1,
      SmallLocalAngularBranch β r hr) : SmallLocal := by
  exact smallLocal_of_angularBranch_and_scalarCalibration hBranch
    smallLocalEndpointIdentity_exact smallLocalAbsoluteMomentBound_exact

/-- `localsmallalpha3`: the near-zero removal local law at the original cutoff
and rate. -/
theorem smallLocal_via_weightedAngularBranch : SmallLocal := by
  exact smallLocal_of_exact_weightedAngularBranch smallLocalAngularBranch_exact

end LevyProbe
