import LambertDigits.Foundations.Canonical.Foundations_Entropy.CrossEntropy
import LambertDigits.Foundations.Entropy.FrameworkData

/-! # Exact connection of cross entropy to the framework definitions

The finite alphabet types in the auxiliary results are kept distinct
from the countable target types of the framework. This module proves
explicitly that restricting to a finite support preserves entropy and
formulates Lemma directly with `discreteEntropyBit`.
-/

open Finset Real
open scoped Classical

noncomputable section

namespace LambertDigits.Foundations.Entropy

open LambertDigits.Digits.Foundation.EntropyTransfer

theorem image_mass_eq_weighted_pushforward {Ω α : Type*}
    (p : Ω → ℝ) (X : Ω → α) :
    imageMass p X = weightedPushforward p X := by
  funext a
  simp only [imageMass, weightedPushforward, weightedEventMass,
    Set.indicator_apply, Set.mem_setOf_eq]

theorem image_mass_zero_outside {Ω α : Type*}
    (p : Ω → ℝ) (X : Ω → α) (C : Finset α) (hX : ∀ ω, X ω ∈ C)
    {a : α} (ha : a ∉ C) : imageMass p X a = 0 := by
  have hne (ω : Ω) : X ω ≠ a := fun he => ha (he ▸ hX ω)
  simp [imageMass, hne]

/-- Framework entropy agrees exactly with entropy on the finite range,
including arbitrary sources with infinite support. -/
theorem discrete_entropy_bit_subtype {Ω α : Type*}
    (p : Ω → ℝ) (X : Ω → α) (C : Finset α) (hX : ∀ ω, X ω ∈ C) :
    discreteEntropyBit p X =
      LambertDigits.Averages.finiteEntropy
        (weightedPushforward p (fun ω => (⟨X ω, hX ω⟩ : ↥C))) := by
  have hsub (a : ↥C) :
      weightedPushforward p (fun ω => (⟨X ω, hX ω⟩ : ↥C)) a =
        imageMass p X a.val := by
    simp only [weightedPushforward, weightedEventMass, imageMass,
      Set.indicator_apply, Set.mem_setOf_eq, Subtype.ext_iff]
  have hsum : (∑' a, -(imageMass p X a) * log (imageMass p X a)) =
      ∑ a ∈ C, negMulLog (imageMass p X a) := by
    rw [tsum_eq_sum (s := C)]
    · rfl
    · intro a ha
      rw [image_mass_zero_outside p X C hX ha]
      simp
  unfold discreteEntropyBit LambertDigits.Averages.finiteEntropy
  rw [hsum]
  congr 1
  symm
  calc
    _ = ∑ a : ↥C, negMulLog (imageMass p X a.val) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hsub]
    _ = ∑ a ∈ C, negMulLog (imageMass p X a) :=
      Finset.sum_coe_sort C (fun a => negMulLog (imageMass p X a))

/-- Lemma directly on the joint discrete coupling space, using the
framework's definition of entropy in bits. The coarse record alphabet is
arbitrary. Only the output and remainder have finite ranges.
-/
theorem cross_entropy_framework
    {Ω α β γ : Type*} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (W : Ω → β) (A : β → Ω → α) (η : β → Ω → γ)
    (C : Finset α) (R : Finset β)
    (hW : ∀ ω, W ω ∈ R) (hA : ∀ w ∈ R, ∀ ω, A w ω ∈ C)
    (g : β → γ → ℝ) (hg : ∀ w ∈ R, ∀ e, 0 ≤ g w e)
    (hatom : ∀ w ∈ R, ∀ c e,
      (∑' ω, if A w ω = c ∧ η w ω = e then p ω else 0) ≤
        (∑' ω, if η w ω = e then p ω else 0) * (2 : ℝ) ^ (-g w e)) :
    Summable (fun ω => p ω * g (W ω) (η (W ω) ω)) ∧
      (∑' ω, p ω * g (W ω) (η (W ω) ω)) - discreteEntropyBit p W ≤
        discreteEntropyBit p (fun ω => A (W ω) ω) := by
  let Wf : Ω → ↥R := fun ω => ⟨W ω, hW ω⟩
  let Af : ↥R → Ω → ↥C := fun w ω => ⟨A w.val ω, hA w.val w.property ω⟩
  let ηf : ↥R → Ω → γ := fun w ω => η w.val ω
  let gf : ↥R → γ → ℝ := fun w e => g w.val e
  have hid : ∀ ω, weightedPushforward p (fun ω => ω) ω = p ω := by
    intro ω
    simp [weightedPushforward, weightedEventMass, Set.indicator]
  have hg' : ∀ w e, 0 ≤ gf w e := fun w e => hg w.val w.property e
  have hatom' : ∀ (w : ↥R) (c : ↥C) e,
      weightedEventMass p {ω | Af w ω = c ∧ ηf w ω = e} ≤
        weightedEventMass p {ω | ηf w ω = e} * (2 : ℝ) ^ (-gf w e) := by
    intro w c e
    simpa only [weightedEventMass, Set.indicator_apply, Set.mem_setOf_eq,
      Af, ηf, gf, Subtype.ext_iff] using hatom w.val w.property c.val e
  have h := cross_entropy_with_remainder hp hs p (fun ω => ω) Wf Af ηf
    hid hp hs gf hg' hatom'
  have hactual : ∀ ω, A (W ω) ω ∈ C := fun ω => hA (W ω) (hW ω) ω
  have hWentropy := discrete_entropy_bit_subtype p W R hW
  have hAentropy := discrete_entropy_bit_subtype p (fun ω => A (W ω) ω) C hactual
  change Summable (fun ω => p ω * g (W ω) (η (W ω) ω)) ∧
      (∑' ω, p ω * g (W ω) (η (W ω) ω)) -
        LambertDigits.Averages.finiteEntropy
          (weightedPushforward p (fun ω => (⟨W ω, hW ω⟩ : ↥R))) ≤
        LambertDigits.Averages.finiteEntropy
          (weightedPushforward p (fun ω => (⟨A (W ω) ω, hactual ω⟩ : ↥C))) at h
  rw [← hWentropy, ← hAentropy] at h
  exact h

#print axioms discrete_entropy_bit_subtype
#print axioms cross_entropy_framework

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.discrete_entropy_bit_subtype
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.cross_entropy_framework
