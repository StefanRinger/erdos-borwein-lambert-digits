import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableArithmeticCoupling

/-!
# The original finite arithmetic sample coupled to the full Poisson source

A finite `Sample` is embedded as its exact zero-extended countable weight.
The coupling keeps every original point and every original observable law,
while its second marginal is the untruncated product-Poisson law. The
sample space of the coupling is infinite when the reference support is.
The remaining analytic input in an application is a bound for the actual
half-L1 distance between `S.law F` and the full Poisson law.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

namespace Sample

variable {Ω X Y : Type*} (S : Sample Ω)

/-- Exact extension by zero outside the original finite sample. -/
def countableWeight (ω : Ω) : ℝ := if ω ∈ S.s then S.w ω else 0

theorem countableWeight_nonneg (ω : Ω) : 0 ≤ S.countableWeight ω := by
  unfold countableWeight
  split_ifs with h
  · exact S.w_nonneg ω h
  · exact le_refl _

theorem countableWeight_hasSum : HasSum S.countableWeight 1 := by
  have hs : HasSum S.countableWeight (∑ ω ∈ S.s, S.countableWeight ω) :=
    hasSum_sum_of_ne_finset_zero (s := S.s) (f := S.countableWeight) (fun ω hω => by simp only [countableWeight, if_neg hω])
  have he : (∑ ω ∈ S.s, S.countableWeight ω) = 1 := by
    calc
      _ = ∑ ω ∈ S.s, S.w ω := sum_congr rfl fun ω hω => by
        simp only [countableWeight, if_pos hω]
      _ = 1 := S.sum_w
  rwa [he] at hs

/-- The count law is exactly the unchanged finite empirical law. -/
theorem weightedPushforward_countableWeight [DecidableEq X] (F : Ω → X) (x : X) :
    weightedPushforward S.countableWeight F x = S.law F x := by
  unfold weightedPushforward weightedEventMass
  rw [tsum_eq_sum (s := S.s) (fun ω hω => by
    simp [Set.indicator, countableWeight, hω])]
  unfold law
  rw [sum_filter]
  apply sum_congr rfl
  intro ω hω
  simp [Set.indicator, countableWeight, hω]

/-- This is a countable joint law, not a finitely supported `Sample` of
raw Poisson vectors. -/
def referenceCoupling (F : Ω → X) (q : X → ℝ) : Ω × X → ℝ :=
  arithmeticCoupling S.countableWeight F q

theorem referenceCoupling_nonneg {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (F : Ω → X) (z : Ω × X) : 0 ≤ S.referenceCoupling F q z :=
  arithmeticCoupling_nonneg S.countableWeight_nonneg hq S.countableWeight_hasSum F z

theorem referenceCoupling_hasSum {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hsq : HasSum q 1) (F : Ω → X) : HasSum (S.referenceCoupling F q) 1 :=
  arithmeticCoupling_hasSum S.countableWeight_nonneg hq S.countableWeight_hasSum hsq F

/-- No new original sample point is introduced by the countable extension. -/
theorem referenceCoupling_zero_outside (F : Ω → X) (q : X → ℝ)
    (ω : Ω) (hω : ω ∉ S.s) (x : X) : S.referenceCoupling F q (ω, x) = 0 := by
  simp only [referenceCoupling, arithmeticCoupling, arithmeticCouplingDiagonal,
    arithmeticCouplingRemainder, arithmeticResidual, arithmeticAccepted,
    countableWeight, if_neg hω, zero_mul, sub_self, zero_div, ite_self, add_zero]

/-- In particular, the original uniform progression sample remains exactly
uniform on precisely the same points. -/
theorem referenceCoupling_original_marginal {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hsq : HasSum q 1) (F : Ω → X) (ω : Ω) :
    weightedPushforward (S.referenceCoupling F q) Prod.fst ω = S.countableWeight ω :=
  arithmeticCoupling_left S.countableWeight_nonneg hq S.countableWeight_hasSum hsq F ω

theorem referenceCoupling_reference_marginal {q : X → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hsq : HasSum q 1) (F : Ω → X) (x : X) :
    weightedPushforward (S.referenceCoupling F q) Prod.snd x = q x :=
  arithmeticCoupling_right S.countableWeight_nonneg hq S.countableWeight_hasSum hsq F x

/-- W is still the same function of the original arithmetic point. Its
law, and therefore its finite entropy cost, is unchanged. -/
theorem referenceCoupling_original_observable [DecidableEq Y]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (W : Ω → Y) (w : Y) :
    weightedPushforward (S.referenceCoupling F q) (fun z => W z.1) w = S.law W w := by
  rw [referenceCoupling, arithmeticCoupling_preserves_observable
    S.countableWeight_nonneg hq S.countableWeight_hasSum hsq F W w]
  exact S.weightedPushforward_countableWeight W w

theorem referenceCoupling_mismatch_le_TV [DecidableEq X]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1) (F : Ω → X) :
    weightedEventMass (S.referenceCoupling F q) {z | F z.1 ≠ z.2} ≤
      countableTV (S.law F) q := by
  have hh := arithmeticCoupling_mismatch_le_TV S.countableWeight_nonneg hq
    S.countableWeight_hasSum hsq F
  rw [funext (S.weightedPushforward_countableWeight F)] at hh
  exact hh

/-- Applying any actual code with the unchanged remainder can only shrink
its mismatch event. This covers the full masked/outside code whenever its
raw input is the entire original count vector. -/
theorem referenceCoupling_code_mismatch_le_TV [DecidableEq X] {C : Type*}
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (W : Ω → Y) (code : Y → X → C) :
    weightedEventMass (S.referenceCoupling F q)
      {z | code (W z.1) (F z.1) ≠ code (W z.1) z.2} ≤ countableTV (S.law F) q := by
  apply (weightedEventMass_mono (S.referenceCoupling_nonneg hq F)
    (S.referenceCoupling_hasSum hq hsq F).summable ?_).trans
      (S.referenceCoupling_mismatch_le_TV hq hsq F)
  intro z hz heq
  exact hz (congrArg (code (W z.1)) heq)

variable {ι : Type*} [Fintype ι]

/-- The actual full product-Poisson reference, at arbitrary nonnegative
coordinate means, with no cutoff or finite-support claim. -/
def poissonReferenceCoupling (F : Ω → ι → ℕ) (mu : ι → ℝ) : Ω × (ι → ℕ) → ℝ :=
  S.referenceCoupling F (poissonProductWeight mu)

theorem poissonReferenceCoupling_spec (F : Ω → ι → ℕ) (mu : ι → ℝ)
    (hmu : ∀ i, 0 ≤ mu i) :
    (∀ z, 0 ≤ S.poissonReferenceCoupling F mu z) ∧
      HasSum (S.poissonReferenceCoupling F mu) 1 ∧
      (∀ ω, weightedPushforward (S.poissonReferenceCoupling F mu) Prod.fst ω =
        S.countableWeight ω) ∧
      (∀ x, weightedPushforward (S.poissonReferenceCoupling F mu) Prod.snd x =
        poissonProductWeight mu x) ∧
      weightedEventMass (S.poissonReferenceCoupling F mu) {z | F z.1 ≠ z.2} ≤
        countableTV (S.law F) (poissonProductWeight mu) :=
  ⟨S.referenceCoupling_nonneg (poissonProductWeight_nonneg hmu) F,
    S.referenceCoupling_hasSum (poissonProductWeight_nonneg hmu) (hasSum_poissonProductWeight hmu) F,
    S.referenceCoupling_original_marginal (poissonProductWeight_nonneg hmu)
      (hasSum_poissonProductWeight hmu) F,
    S.referenceCoupling_reference_marginal (poissonProductWeight_nonneg hmu)
      (hasSum_poissonProductWeight hmu) F,
    S.referenceCoupling_mismatch_le_TV (poissonProductWeight_nonneg hmu)
      (hasSum_poissonProductWeight hmu) F⟩

/-- A quantitative analytic comparison of the actual count-vector laws
immediately supplies the corresponding genuine-coupling error budget. -/
theorem poissonReferenceCoupling_mismatch_of_TV (F : Ω → ι → ℕ) (mu : ι → ℝ)
    (hmu : ∀ i, 0 ≤ mu i) (epsilon : ℝ)
    (hTV : countableTV (S.law F) (poissonProductWeight mu) ≤ epsilon) :
    weightedEventMass (S.poissonReferenceCoupling F mu) {z | F z.1 ≠ z.2} ≤ epsilon :=
  (S.poissonReferenceCoupling_spec F mu hmu).2.2.2.2.trans hTV

end Sample

end
end LambertDigits.Digits.Foundation.EntropyTransfer
