module

public import Gaussian.InterpolationTraceUniformBudget
public import Gaussian.InterpolationTraceEndpointLaw
public import Gaussian.InterpolationTraceMeshTransfer
public import Gaussian.DysonInterpolationPolynomialTimeMesh

/-! The exact common-driver local-law transfer for an arbitrary pair of starts. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace LevyProbe

private theorem abs_dyson_uniform_label_sub_le {n : ℕ} {R : ℝ} {D X Y : ℝ → Fin n → ℝ}
    (hX : DysonPathOn R D X) (hY : DysonPathOn R D Y) (hR : 0 ≤ R)
    {t B : ℝ} (ht : t ∈ Icc (0:ℝ) R) (hB : 0 ≤ B)
    (hIni : ∀ j, |X 0 j-Y 0 j| ≤ B) (i : Fin n) :
    |X t i-Y t i| ≤ Real.sqrt (n:ℝ)*B := by
  have hE := hX.antitoneOn_difference_energy hY (left_mem_Icc.2 hR) ht ht.1
  have hi : (X t i-Y t i)^2 ≤ ∑ j, (X t j-Y t j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (X t j-Y t j)) (Finset.mem_univ i)
  change (∑ j, (X t j-Y t j)^2) ≤ ∑ j, (X 0 j-Y 0 j)^2 at hE
  have hSum : ∑ j, (X 0 j-Y 0 j)^2 ≤ ∑ _j : Fin n, B^2 :=
    Finset.sum_le_sum fun j _ => by
      rw [← sq_abs (X 0 j-Y 0 j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hIni j) _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
  rw [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  exact hi.trans (hE.trans hSum)

/-- A finite Gaussian law for each retained start, plus a common scalar
Brownian signal in every rank, yields the joint time and label local law.
No distributional assumption on either of the two starting arrays is needed. -/
theorem eventually_interpolationTrace_uniformLaw_of_paired_starts
    {ε q q' D : ℝ} (hε : 0 ≤ ε) (hq : q ≤ q') (hq' : 0 ≤ q') (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : ℝ} {X : Ω → ℝ → ℝ → Fin n → ℝ}
    {x₀ v₀ : Ω → Fin n → ℝ}
    {W : Fin n → ℝ≥0 → Ω → ℝ} (_hW : ∀ i, IsBrownianReal (W i) P)
    {σ : ℝ} (_hσ : 0 ≤ σ) (_hσ₁ : σ ≤ 1)
    {lo hi : Fin n} (_h : lo < hi) {p : ℝ} (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1)
    {u v : ℝ → ℝ} (_hu : Measurable u) (_hv : Measurable v)
    (I : Set ℝ) (_hI : ∀ η ∈ I, (n : ℝ)⁻¹ ≤ η)
    {T G L F : ℝ} (_hT : 0 ≤ T) (_hT₁ : T ≤ 1) (_hR : T+((n : ℝ)^16)⁻¹ ≤ R) (_hL : 0 ≤ L)
    (_hMesh : L*((n : ℝ)^k)⁻¹ ≤ ((n : ℝ)^3)⁻¹)
    (_hMargin : q'*(L*((n : ℝ)^k)⁻¹) ≤ (q'-q)*G)
    (_hV : ∀ t ∈ Icc (lo : ℝ) (hi : ℝ), |v t| ≤ L)
    (good : Set Ω)
    (_hStart : P.real goodᶜ ≤ (n : ℝ)^(-(D+(k : ℝ)+20)))
    (_hInitialSpeed : ∀ ω ∈ good, ∀ i, Real.sqrt (n : ℝ)*|v₀ ω i| ≤ L),
    let ψ := fun a => affineSpectralPosition u v a
    let J := fun a b => Icc (b*ψ a lo) (b*ψ a hi)
    let d := fun a ω => affineSpectralPosition (x₀ ω) (v₀ ω) a
    let μ := fun (ω : Ω) a => interpolationReferenceMeasure p lo hi (ψ a) (d a ω)
    (∀ᵐ ω ∂P, ∀ a : Icc (0 : ℝ) 1, X ω a.val 0 = d a.val ω ∧
      DysonPathOn R (fun t i => σ*W i t.toNNReal ω) (X ω a.val)) →
    (∀ a ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) R,
      HasLaw (fun ω => (d a ω,X ω a t))
        (((P.map (d a)).prod (goe n)).map (fun r : (Fin n → ℝ) × UpperEntries n =>
          (r.1,ascendingGOEEigenvalue (diagonalEntries r.1+Real.sqrt t • r.2)))) P) →
    (∀ a ∈ Icc (0 : ℝ) 1, ψ a lo ≤ -G ∧ G ≤ ψ a hi) →
    (∀ s ∈ Icc (0 : ℝ) T, ∀ a ∈ Icc (0 : ℝ) 1, ∀ ω ∈ good,
      (gaussianFrom (diagonalEntries (d a ω)) s).real {y | ∃ E ∈ J a q', ∃ η ∈ I,
        F*(n : ℝ)^ε/((n : ℝ)*η) < ‖traceResolvent y E η-
          freeSpectralMeasureStieltjes (μ ω a) s ((E : ℂ)+(η : ℂ)*Complex.I)‖} ≤
          (n : ℝ)^(-(D+(k : ℝ)+20))) →
    P.real {ω | ∃ a ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) T,
      ∃ E ∈ J a q, ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
      (F+1)*(n : ℝ)^ε/((n : ℝ)*η) <
        ‖stieltjesVector (X ω a t) z-freeSpectralMeasureStieltjes (μ ω a) t z‖} ≤
          (n : ℝ)^(-D) := by
  let Q := D+(k : ℝ)+20
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    eventually_measureReal_dyson_polynomialTimeMesh_bad_le_of_stepRoom Q] with n hn hMotion
  intro Ω _ P _ R X x₀ v₀ W hW σ hσ hσ₁ lo hi h p hp₀ hp₁ u v hu hv I hI
    T G L F hT hT₁ hR hL hMesh hMargin hV good hStart hInitialSpeed ψ J d μ hPath hLaw hEnds hNode
  let N : ℝ := n
  have hN₄ : 4 ≤ N := by unfold N; exact_mod_cast hn
  have hN₁ : 1 ≤ N := by linarith only [hN₄]
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hζ : 1 ≤ Real.sqrt N := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN₁
  let A := Icc (0 : ℝ) 1
  let B := {ω : Ω | ∀ a : A, X ω a 0 = d a ω ∧
    DysonPathOn R (fun t i => σ*W i t.toNNReal ω) (X ω a)}
  let G' := good∩B
  have hStart' : P.real G'ᶜ ≤ N^(-Q) := by
    have he : G'ᶜ =ᵐ[P] goodᶜ := by
      filter_upwards [hPath] with ω hω
      have hB : ω ∈ B := hω
      simp only [G',mem_compl_iff,mem_inter_iff,hB,and_true]
    rw [measureReal_congr he]
    exact hStart
  have hGraph : ∀ᵐ ω ∂P, ∀ a : A,
      DysonPathOn R (fun t i => σ*W i t.toNNReal ω) (X ω a) :=
    hPath.mono fun ω hω a => (hω a).2
  have hMotion' := hMotion hW hT hT₁ hR hσ hσ₁ hGraph
  have hPos (η : ℝ) (hη : η ∈ I) : 0 < η := (inv_pos.mpr hN).trans_le (hI η hη)
  have hSpeed (ω : Ω) (hω : ω ∈ good) (i : Fin n) :
      |v₀ ω i| ≤ L/Real.sqrt N :=
    (le_div_iff₀ (zero_lt_one.trans_le hζ)).2 (by rw [mul_comm]; exact hInitialSpeed ω hω i)
  have hAffine (a b x : ℝ) (hx : x ∈ Icc (lo : ℝ) (hi : ℝ)) :
      |ψ b x-ψ a x| ≤ L*|a-b| := by
    change |(u x+b*v x)-(u x+a*v x)| ≤ _
    rw [show u x+b*v x-(u x+a*v x) = (b-a)*v x by ring,abs_mul,abs_sub_comm b a,mul_comm L]
    exact mul_le_mul_of_nonneg_left (hV x hx) (abs_nonneg _)
  have hLo : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast h.le
  have hWindow (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ A) (hab : |a-b| ≤ (N^k)⁻¹) :
      J a q ⊆ J b q' :=
    scaledBulkWindow_subset_of_endpoint_motion hq hq' (hEnds a ha).1 (hEnds a ha).2
      ((hAffine a b lo ⟨le_rfl,hLo⟩).trans (mul_le_mul_of_nonneg_left hab hL))
      ((hAffine a b hi ⟨hLo,le_rfl⟩).trans (mul_le_mul_of_nonneg_left hab hL)) hMargin
  have hT' : T ≤ R := by linarith only [hR,show 0 ≤ (N^16)⁻¹ by positivity]
  have hTrack (ω : Ω) (hω : ω ∈ G') (a : ℝ) (ha : a ∈ A)
      (b : ℝ) (hb : b ∈ A) (hab : |a-b| ≤ (N^k)⁻¹)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin n) :
      |X ω b t i-X ω a t i| ≤ (N^3)⁻¹ := by
    have hA := hω.2 ⟨a,ha⟩
    have hB := hω.2 ⟨b,hb⟩
    have hDiff (j : Fin n) : |X ω b 0 j-X ω a 0 j| ≤ (L/Real.sqrt N)*|a-b| := by
      rw [hB.1,hA.1]
      change |(x₀ ω j+b*v₀ ω j)-(x₀ ω j+a*v₀ ω j)| ≤ _
      rw [show (x₀ ω j+b*v₀ ω j)-(x₀ ω j+a*v₀ ω j) = v₀ ω j*(b-a) by ring,
        abs_mul,abs_sub_comm b a]
      exact mul_le_mul_of_nonneg_right (hSpeed ω hω.1 j) (abs_nonneg _)
    have h := abs_dyson_uniform_label_sub_le hB.2 hA.2 (by linarith only [hT',hT])
      ⟨ht.1,ht.2.trans hT'⟩ (B := (L/Real.sqrt N)*|a-b|) (by positivity) hDiff i
    rw [← mul_assoc,mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le hζ))] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hab hL).trans hMesh)
  have hRef (ω : Ω) (hω : ω ∈ G') (a : ℝ) (_ha : a ∈ A)
      (b : ℝ) (_hb : b ∈ A) (hab : |a-b| ≤ (N^k)⁻¹) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
      (t : ℝ) (ht : t ∈ Icc s (s+(N^16)⁻¹)) (E : ℝ) (_hE : E ∈ J a q) (η : ℝ) (hη : η ∈ I) :
      let z := (E : ℂ)+(η : ℂ)*Complex.I
      ‖freeSpectralMeasureStieltjes (μ ω b) s z-freeSpectralMeasureStieltjes (μ ω a) t z‖ ≤
        ((N^16)⁻¹/η+L*(N^k)⁻¹)/η^2 := by
    intro z
    have hz : z.im = η := by simp [z,Complex.mul_im]
    have hTrace := norm_interpolationReference_freeStieltjes_sub_le_time_and_label hp₀ hp₁ h hu hv
      (x₀ ω) (v₀ ω) hL hV (fun i => (hSpeed ω hω.1 i).trans
        (div_le_self hL hζ))
      (hz.symm ▸ hPos η hη) (a := b) (b := a) hs.1 ht.1
    simp only [abs_sub_comm b a,hz] at hTrace
    refine hTrace.trans (div_le_div_of_nonneg_right (add_le_add ?_
      (mul_le_mul_of_nonneg_left hab hL)) (sq_nonneg _))
    exact div_le_div_of_nonneg_right (by linarith only [ht.2]) (hPos η hη).le
  have hNodes (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (a : ℝ) (ha : a ∈ A) :
      P.real {ω | ∃ E ∈ J a q', ∃ η ∈ I, let z := (E : ℂ)+(η : ℂ)*Complex.I
        F*N^ε/(N*η) < ‖stieltjesVector (X ω a s) z-freeSpectralMeasureStieltjes (μ ω a) s z‖} ≤
          2*N^(-Q) := by
    have hNod := measureReal_interpolationReference_traceDeviation_le_of_good_starts hs.1
      (hLaw a ha s ⟨hs.1,hs.2.trans hT'⟩)
      hp₀ hp₁ h (measurable_affineSpectralPosition hu hv a) (J a q') I hPos (fun η => F*N^ε/(N*η))
      good (by positivity : 0 ≤ N^(-Q)) hStart (hNode s hs a ha)
    exact hNod.trans_eq (by ring)
  have hMotion'' : P.real {ω | ∃ j : Fin (n^16+1), ∃ a ∈ A,
      ∃ t ∈ Icc (intervalGridPoint 0 T (n^16) j) (intervalGridPoint 0 T (n^16) j+(N^16)⁻¹),
        ∃ i : Fin n, (N^3)⁻¹ < |X ω a t i-X ω a (intervalGridPoint 0 T (n^16) j) i|} ≤ N^(-Q) := by
    refine (measureReal_mono ?_).trans hMotion'
    rintro ω ⟨j,a,ha,t,ht,i,hi⟩
    exact ⟨j,⟨a,ha⟩,t,ht,i,hi⟩
  have hBound := measureReal_interpolationTrace_uniformGrid_bad_le hn hT hT₁ hε hI hMesh hWindow
    (x := X) (m := fun ω a s z => freeSpectralMeasureStieltjes (μ ω a) s z)
    G' hStart' hMotion'' hTrack hRef hNodes
  exact hBound.trans (interpolationTraceUniformGrid_probability_budget (n := n) (by omega) k D)

end LevyProbe
