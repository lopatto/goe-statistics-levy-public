module

public import Gaussian.DysonGOEWindowCoupling
public import Gaussian.AffineSpectralMeasure

/-! The selected common-driver path retains the actual affine start and its conditional law. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace LevyProbe

/-- The selected coupled path in the real-time coordinates used by the local law. -/
def dysonGOEWindowTraceTrack {n : ℕ} {Ω : Type*} {T : ℝ≥0}
    (x₀ : Ω → Fin n → ℝ) (C : Ω → DysonWindowPath n T)
    (S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T)
    (ω : Ω × UpperEntries n) (a t : ℝ) : Fin n → ℝ :=
  extendDysonWindowPath (NNReal.coe_nonneg T) (S (dysonGOEInterpolatedStart x₀ a ω,C ω.1)) t

/-- The matrix coupling uses the same affine start as the mixed spectral reference. -/
theorem dysonGOEInterpolatedStart_eq_affine {n : ℕ} {Ω : Type*} (x₀ : Ω → Fin n → ℝ)
    (a : ℝ) (ω : Ω × UpperEntries n) :
    dysonGOEInterpolatedStart x₀ a ω =
      affineSpectralPosition (ascendingGOEEigenvalue ω.2)
        (fun i => x₀ ω.1 i-ascendingGOEEigenvalue ω.2 i) a := by
  funext i
  change a*x₀ ω.1 i+(1-a)*ascendingGOEEigenvalue ω.2 i =
    ascendingGOEEigenvalue ω.2 i+a*(x₀ ω.1 i-ascendingGOEEigenvalue ω.2 i)
  ring

/-- Fixing one label and time retains the affine start in the exact conditional Gaussian law. -/
theorem hasLaw_dysonGOEWindowTraceTrack_endpoint
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0}
    {x₀ : Ω → Fin n → ℝ} {C : Ω → DysonWindowPath n T}
    {S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T}
    (hS : DysonGOEWindowCoupling P x₀ C S)
    {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)) :
    let D := dysonGOEInterpolatedStart x₀ a
    let Q := P.prod (goe n)
    HasLaw (fun ω => (D ω,dysonGOEWindowTraceTrack x₀ C S ω a t))
      (((Q.map D).prod (goe n)).map (fun v : (Fin n → ℝ) × UpperEntries n =>
        (v.1,ascendingGOEEigenvalue (diagonalEntries v.1+Real.sqrt t • v.2)))) Q := by
  intro D Q
  have hLaw := hS.endpoint_law ha ⟨t,ht⟩
  have he : (fun ω => (D ω,dysonGOEWindowTraceTrack x₀ C S ω a t)) =
      fun ω => (D ω,S (D ω,C ω.1) ⟨t,ht⟩) := by
    funext ω
    rw [dysonGOEWindowTraceTrack,extendDysonWindowPath_of_mem _ _ ht]
  rw [he]
  exact hLaw

/-- The exact selected common solution satisfies the Brownian integral equation
on the product space, simultaneously for every label. -/
theorem ae_dysonGOEWindowTraceTrack_commonSignal
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {x₀ : Ω → Fin n → ℝ} {C : Ω → DysonWindowPath n T}
    {S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T}
    {W : Fin n → ℝ≥0 → Ω → ℝ} {σ : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ) (T : ℝ), C ω t = σ • (fun i => W i t.val.toNNReal ω))
    (hG : ∀ᵐ ω ∂(P.prod (goe n)), ∀ a : Icc (0 : ℝ) 1,
      ((dysonGOEInterpolatedStart x₀ a.val ω,C ω.1),S (dysonGOEInterpolatedStart x₀ a.val ω,C ω.1)) ∈
        dysonWindowSolutionGraph n (NNReal.coe_nonneg T)) :
    ∀ᵐ ω ∂(P.prod (goe n)), ∀ a : Icc (0 : ℝ) 1,
      dysonGOEWindowTraceTrack x₀ C S ω a.val 0 = dysonGOEInterpolatedStart x₀ a.val ω ∧
      DysonPathOn (T : ℝ) (fun t i => σ*W i t.toNNReal ω.1)
        (dysonGOEWindowTraceTrack x₀ C S ω a.val) := by
  have hP : MeasurePreserving (Prod.fst : Ω × UpperEntries n → Ω) (P.prod (goe n)) P :=
    measurePreserving_fst
  filter_upwards [hG,hP.quasiMeasurePreserving.ae hC] with ω hG hC a
  let Z := dysonGOEWindowTraceTrack x₀ C S ω a.val
  have hG := hG a
  change Z 0 = dysonGOEInterpolatedStart x₀ a.val ω ∧
    DysonPathOn (T : ℝ) (extendDysonWindowPath (NNReal.coe_nonneg T) (C ω.1)) Z at hG
  refine ⟨hG.1,hG.2.continuousOn,hG.2.strictMono,?_⟩
  intro t ht i
  have hEq := hG.2.integral_eq t ht i
  rw [extendDysonWindowPath_of_mem _ _ ht,hC ⟨t,ht⟩] at hEq
  exact hEq

/-- Polynomial control of the initial displacement gives a deterministic
label modulus by the original same-driver contraction. -/
theorem abs_dysonGOEWindowTraceTrack_label_sub_le
    {n : ℕ} {Ω : Type*} {T : ℝ≥0} {x₀ : Ω → Fin n → ℝ}
    {C : Ω → DysonWindowPath n T}
    {S : (Fin n → ℝ) × DysonWindowPath n T → DysonWindowPath n T}
    (ω : Ω × UpperEntries n) {a b t L : ℝ} (hL : 0 ≤ L) (ht : t ∈ Icc (0 : ℝ) (T : ℝ))
    {D : ℝ → Fin n → ℝ}
    (hA₀ : dysonGOEWindowTraceTrack x₀ C S ω a 0 = dysonGOEInterpolatedStart x₀ a ω)
    (hB₀ : dysonGOEWindowTraceTrack x₀ C S ω b 0 = dysonGOEInterpolatedStart x₀ b ω)
    (hA : DysonPathOn (T : ℝ) D (dysonGOEWindowTraceTrack x₀ C S ω a))
    (hB : DysonPathOn (T : ℝ) D (dysonGOEWindowTraceTrack x₀ C S ω b))
    (hStart : ∀ i, |x₀ ω.1 i-ascendingGOEEigenvalue ω.2 i| ≤ L) (i : Fin n) :
    |dysonGOEWindowTraceTrack x₀ C S ω a t i-dysonGOEWindowTraceTrack x₀ C S ω b t i| ≤
      Real.sqrt (n : ℝ)*L*|a-b| := by
  let X := dysonGOEWindowTraceTrack x₀ C S ω a
  let Y := dysonGOEWindowTraceTrack x₀ C S ω b
  have hE := hA.antitoneOn_difference_energy hB
    (left_mem_Icc.2 (NNReal.coe_nonneg T)) ht ht.1
  have hi : (X t i-Y t i)^2 ≤ ∑ j, (X t j-Y t j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (X t j-Y t j)) (Finset.mem_univ i)
  change (∑ j, (X t j-Y t j)^2) ≤ ∑ j, (X 0 j-Y 0 j)^2 at hE
  have hInit (j : Fin n) : (X 0 j-Y 0 j)^2 ≤ (L*|a-b|)^2 := by
    rw [← sq_abs (X 0 j-Y 0 j)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    rw [show X 0 = _ from hA₀,show Y 0 = _ from hB₀,dysonGOEInterpolatedStart_eq_affine,
      dysonGOEInterpolatedStart_eq_affine,affineSpectralPosition,affineSpectralPosition]
    rw [show ascendingGOEEigenvalue ω.2 j+a*(x₀ ω.1 j-ascendingGOEEigenvalue ω.2 j)-
      (ascendingGOEEigenvalue ω.2 j+b*(x₀ ω.1 j-ascendingGOEEigenvalue ω.2 j)) =
      (x₀ ω.1 j-ascendingGOEEigenvalue ω.2 j)*(a-b) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right (hStart j) (abs_nonneg _)
  have hSum : ∑ j, (X 0 j-Y 0 j)^2 ≤ ∑ _j : Fin n, (L*|a-b|)^2 :=
    Finset.sum_le_sum fun j _ => hInit j
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
  rw [sq_abs,mul_assoc,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  exact hi.trans (hE.trans hSum)

end LevyProbe
