import LambertDigits.Foundations.Canonical.Foundations_Entropy.FiniteEntropy
import Mathlib.Analysis.Convex.Jensen

/-!
# Entropy concavity for the actual residue-class mixture

The source laws may differ and have infinite support.
The common finite range is an explicit parameter.
The mixture weights are equal, as in μ_N in the paper.
-/

open Finset Real
open scoped Classical

noncomputable section

namespace LambertDigits.Foundations.Entropy

open LambertDigits.Digits.Foundation.EntropyTransfer

/-- Jensen's inequality for finite entropy in bits; normalization of
the vectors is unnecessary for concavity. -/
theorem finite_entropy_bit_mixture {α : Type*} [Fintype α]
    {Q : ℕ} (hQ : 0 < Q) (p : Fin Q → α → ℝ)
    (hp : ∀ s a, 0 ≤ p s a) :
    (∑ s, LambertDigits.Averages.finiteEntropy (p s)) / Q ≤
      LambertDigits.Averages.finiteEntropy (fun a => (∑ s, p s a) / Q) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hw : ∑ _s : Fin Q, (1 : ℝ) / Q = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hjensen (a : α) : (∑ s, negMulLog (p s a)) / Q ≤
      negMulLog ((∑ s, p s a) / Q) := by
    have h := concaveOn_negMulLog.le_map_sum (t := univ)
      (w := fun _ : Fin Q => (1 : ℝ) / Q) (p := fun s => p s a)
      (fun _ _ => by positivity) hw (fun s _ => hp s a)
    simp only [smul_eq_mul] at h
    rw [← mul_sum, ← mul_sum] at h
    simpa only [one_div, mul_comm, div_eq_mul_inv, mul_one, one_mul] using h
  calc
    (∑ s, LambertDigits.Averages.finiteEntropy (p s)) / Q =
        ((∑ s, ∑ a, negMulLog (p s a)) / Q) / log 2 := by
      simp only [LambertDigits.Averages.finiteEntropy, ← sum_div]
      ring
    _ = ((∑ a, ∑ s, negMulLog (p s a)) / Q) / log 2 := by rw [sum_comm]
    _ = (∑ a, (∑ s, negMulLog (p s a)) / Q) / log 2 := by rw [sum_div]
    _ ≤ (∑ a, negMulLog ((∑ s, p s a) / Q)) / log 2 :=
      div_le_div_of_nonneg_right (sum_le_sum (fun a _ => hjensen a)) (log_pos one_lt_two).le
    _ = LambertDigits.Averages.finiteEntropy (fun a => (∑ s, p s a) / Q) := rfl

/-- Equally weighted mixture of the actual given discrete laws. -/
def uniformMixedMass {Ω : Type*} {Q : ℕ} (p : Fin Q → Ω → ℝ)
    (x : Fin Q × Ω) : ℝ := p x.1 x.2 / Q

theorem uniform_mixed_mass_nonneg {Ω : Type*} {Q : ℕ}
    (p : Fin Q → Ω → ℝ) (hp : ∀ s ω, 0 ≤ p s ω) (x : Fin Q × Ω) :
    0 ≤ uniformMixedMass p x := div_nonneg (hp x.1 x.2) (Nat.cast_nonneg Q)

/-- The mixture is itself a normalized probability law. -/
theorem uniform_mixed_mass_has_sum {Ω : Type*} {Q : ℕ} (hQ : 0 < Q)
    (p : Fin Q → Ω → ℝ) (hp : ∀ s ω, 0 ≤ p s ω)
    (hs : ∀ s, HasSum (p s) 1) : HasSum (uniformMixedMass p) 1 := by
  have hQr0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have htsum (s : Fin Q) : (∑' ω, p s ω) = 1 := (hs s).tsum_eq
  have hsum : Summable (uniformMixedMass p) := by
    apply (summable_prod_of_nonneg (uniform_mixed_mass_nonneg p hp)).mpr
    constructor
    · intro s
      exact (hs s).summable.div_const Q
    · exact (hasSum_fintype _).summable
  have htotal : (∑' x, uniformMixedMass p x) = 1 := by
    rw [hsum.tsum_prod, tsum_fintype]
    simp only [uniformMixedMass, tsum_div_const, htsum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simpa only [htotal] using hsum.hasSum

/-- The observed mass under the actual mixture is exactly the average
of the observed masses under its components. -/
theorem image_mass_mixture {Ω α : Type*} {Q : ℕ} (hQ : 0 < Q)
    (p : Fin Q → Ω → ℝ) (hp : ∀ s ω, 0 ≤ p s ω)
    (hs : ∀ s, HasSum (p s) 1) (X : Fin Q × Ω → α) (a : α) :
    imageMass (uniformMixedMass p) X a =
      (∑ s, imageMass (p s) (fun ω => X (s, ω)) a) / Q := by
  have hm := uniform_mixed_mass_has_sum hQ p hp hs
  have hsum : Summable (fun x : Fin Q × Ω =>
      if X x = a then uniformMixedMass p x else 0) := by
    refine (hm.summable.indicator {x | X x = a}).congr ?_
    intro x
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  unfold imageMass
  rw [hsum.tsum_prod, tsum_fintype]
  calc
    _ = ∑ s : Fin Q, (∑' ω, if X (s, ω) = a then p s ω else 0) / Q := by
      apply sum_congr rfl
      intro s _
      have hfun : (fun ω => if X (s, ω) = a then uniformMixedMass p (s, ω) else 0) =
          fun ω => (if X (s, ω) = a then p s ω else 0) / Q := by
        funext ω
        by_cases h : X (s, ω) = a <;> simp [uniformMixedMass, h]
      rw [hfun, tsum_div_const]
    _ = _ := by rw [sum_div]

/-- Entropy concavity on the common finite alphabet, directly in the
framework definition and for the actual component laws. -/
theorem discrete_entropy_bit_mixture {Ω α : Type*} {Q : ℕ} (hQ : 0 < Q)
    (p : Fin Q → Ω → ℝ) (hp : ∀ s ω, 0 ≤ p s ω)
    (hs : ∀ s, HasSum (p s) 1) (X : Fin Q × Ω → α)
    (C : Finset α) (hX : ∀ x, X x ∈ C) :
    (∑ s, discreteEntropyBit (p s) (fun ω => X (s, ω))) / Q ≤
      discreteEntropyBit (uniformMixedMass p) X := by
  let Xf : Fin Q × Ω → ↥C := fun x => ⟨X x, hX x⟩
  let q : Fin Q → ↥C → ℝ := fun s => weightedPushforward (p s) (fun ω => Xf (s, ω))
  have hq : ∀ s a, 0 ≤ q s a := fun s a =>
    weightedEventMass_nonneg (hp s) _
  have hcomponent (s : Fin Q) :
      discreteEntropyBit (p s) (fun ω => X (s, ω)) =
        LambertDigits.Averages.finiteEntropy (q s) :=
    discrete_entropy_bit_subtype (p s) (fun ω => X (s, ω)) C (fun ω => hX (s, ω))
  have hmixture : weightedPushforward (uniformMixedMass p) Xf =
      fun a => (∑ s, q s a) / Q := by
    funext a
    rw [← image_mass_eq_weighted_pushforward]
    rw [image_mass_mixture hQ p hp hs]
    congr 1
  rw [discrete_entropy_bit_subtype (uniformMixedMass p) X C hX]
  change _ ≤ LambertDigits.Averages.finiteEntropy (weightedPushforward (uniformMixedMass p) Xf)
  rw [hmixture]
  simp_rw [hcomponent]
  exact finite_entropy_bit_mixture hQ q hq

#print axioms uniform_mixed_mass_has_sum
#print axioms discrete_entropy_bit_mixture

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.uniform_mixed_mass_has_sum
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.discrete_entropy_bit_mixture
