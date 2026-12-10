import LambertDigits.Profiles.Adaptive.PositiveFrameData

/-! # Exact transport of the genuine AP gain into the single frame scale

The complete source is recoded only once. The arbitrary rest extension off
its finite arithmetic support has zero source mass and hence no expected gain.
No sign or smallness assumption on the interval cap is needed for transport:
the gain has a finite absolute envelope for every value of that cap.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport PositiveFramework PositiveTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Paper: prop:positive (Proposition F.32), absolute summability of the finite-coordinate gain.
This only uses a finite number of hidden coordinates, not independence.
-/
theorem weightedPivotGainSummable {Ω I : Type} [Fintype I]
    (L : DiscreteDistribution Ω) (θ : ℝ) (e : Ω → I → Option ℕ) :
    Summable (fun ω => L.mass ω * pivotGainBits θ
      (Fintype.card (hiddenCoordinate (e ω)))) := by
  have hdom := L.sum.summable.mul_right
    ((Fintype.card I : ℝ) * |logb 2 (1 / θ)|)
  apply hdom.of_norm_bounded
  intro ω
  have hcard : (Fintype.card (hiddenCoordinate (e ω)) : ℝ) ≤
      (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_subtype_le (fun i => e ω i = none)
  calc
    ‖L.mass ω * pivotGainBits θ (Fintype.card (hiddenCoordinate (e ω)))‖ =
        L.mass ω * ((Fintype.card (hiddenCoordinate (e ω)) : ℝ) *
          |logb 2 (1 / θ)|) := by
      simp only [Real.norm_eq_abs, pivotGainBits, abs_mul,
        abs_of_nonneg (L.nonneg ω),
        abs_of_nonneg (show (0 : ℝ) ≤ (Fintype.card (hiddenCoordinate (e ω)) : ℝ)
          from Nat.cast_nonneg _)]
    _ ≤ L.mass ω * ((Fintype.card I : ℝ) * |logb 2 (1 / θ)|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))
        (L.nonneg ω)

/-- Paper: prop:positive (Proposition F.32), exact expected gain in one encoded AP.
The rest is the actual full record on the source support.
-/
theorem positiveFrameGainAtClass (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a)
    (a : Fin (frameworkModulus (dilation s Y))) :
    (∑' k, (positiveFrameScale ψ f B c Γ s Y C).p a k *
      (positiveFrameScale ψ f B c Γ s Y C).gain a
        ((positiveFrameScale ψ f B c Γ s Y C).W a k)
        ((positiveFrameScale ψ f B c Γ s Y C).eta a
          ((positiveFrameScale ψ f B c Γ s Y C).W a k)
          ((positiveFrameScale ψ f B c Γ s Y C).zStar a k))) =
      candidateGainMean ψ f B c Γ s Y a (C a) := by
  let e : FrameState B s Y → Offset (offsets B s Y) → Option ℕ := fun nz =>
    candidateCoarseRecord f B c Γ s Y a
      ((frameRestCode B s Y).decode (frameRest ψ f B s Y a nz.1)) nz.2
  let g : FrameState B s Y → ℝ := fun nz =>
    pivotGainBits (intervalCap c Γ s Y) (Fintype.card (hiddenCoordinate (e nz)))
  have hs : Summable (fun nz => (C a).law.mass nz * g nz) :=
    weightedPivotGainSummable (C a).law (intervalCap c Γ s Y) e
  have hcode := expectationEncoded (frameSourceCode B s Y) (C a).law.mass g hs
  calc
    _ = ∑' k, imageMass (C a).law.mass (frameSourceCode B s Y).encode k *
        g ((frameSourceCode B s Y).decode k) := by
      apply tsum_congr
      intro k
      dsimp only [positiveFrameScale, SourceCode.naturalLaw, g, e]
      rw [(frameCounterCode B s Y).leftInverse, (frameCoarseCode B s Y).leftInverse]
    _ = ∑' nz, (C a).law.mass nz * g nz := hcode.tsum_eq
    _ = candidateGainMean ψ f B c Γ s Y a (C a) := by
      unfold candidateGainMean
      apply tsum_congr
      rintro ⟨n,z⟩
      by_cases hn : n ∈ probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a
      · have he : e (n,z) = candidateCoarseRecord f B c Γ s Y a
            (fullRestRecord ψ f B s Y ⟨a,(n : ℤ)⟩) z := by
          dsimp only [e]
          rw [frameRestAtSource (ψ := ψ) (f := f) (B := B) (s := s) (Y := Y)
            (a := a) (n := n) hn]
        have hcount : Fintype.card (hiddenCoordinate (e (n,z))) =
            Fintype.card (hiddenCoordinate (candidateCoarseRecord f B c Γ s Y a
              (fullRestRecord ψ f B s Y ⟨a,(n : ℤ)⟩) z)) := by
          apply Fintype.card_congr
          exact Equiv.subtypeEquivRight (fun i => by rw [he])
        dsimp only [g]
        rw [hcount]
      · rw [(C a).zeroOutsideSource hn z]
        simp only [zero_mul]

/-- Paper: prop:positive (Proposition F.32), the exact AP average of the reference gain.
This identity is valid at every scale with the supplied genuine couplings.
-/
theorem positiveFrameGain (ψ : ℕ → ℤ) (f : ℕ → ℕ) (B : ℕ) (c Γ : ℝ)
    (s : ℕ → ℝ) (Y : ℝ)
    (C : ∀ a : Fin (frameworkModulus (dilation s Y)),
      ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
        (offsets B s Y) (primeWindow s Y) a) :
    (positiveFrameScale ψ f B c Γ s Y C).middleGain =
      candidateGainAPMean ψ f B c Γ s Y C := by
  unfold FrameworkScale.middleGain candidateGainAPMean
  congr 1
  apply sum_congr rfl
  intro a _
  exact positiveFrameGainAtClass ψ f B c Γ s Y C a

/-- Paper: prop:positive (Proposition F.32), the complete gain lower bound in the actual frame.
All boundary, roughness and retention errors are already contained in candidateGainDeficit.
-/
theorem positiveFrameGainLowerEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℕ} (hf : IsFactorCount f) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ C : ∀ a : Fin (frameworkModulus (dilation s Y)),
        ArithmeticCoupling (sampleScale s Y) (lambda Y) (frameworkModulus (dilation s Y))
          (offsets B s Y) (primeWindow s Y) a,
      ((LambertDigits.Foundations.Entropy.dilations (dilation s Y)).card : ℝ) * (ell Y : ℝ) * logb 2 B *
        (1 - candidateGainDeficit B c Γ s Y) ≤
          (positiveFrameScale ψ f B c Γ s Y C).middleGain := by
  filter_upwards [candidateGainAPLowerEventually hK hs hB hf] with Y hY
  intro C
  rw [positiveFrameGain]
  exact hY C

end LambertDigits.Profiles.Adaptive.Adaptive
