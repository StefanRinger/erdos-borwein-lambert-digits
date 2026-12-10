/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.CompletionInterface

/-! # Transfer from two independent random completions

Paper: `prop:AS-distance` (Proposition E.12), proof component.

Adapted from `CompletionError.completion_transfer_finset`,
`CompletionError.completion_transfer_lower`, and
`CompletionInterface.pPrefix_completion_transfer_lower` in the
Apache-2.0 OpenAI source. Both factors now use their own random
completion. The expectation identity is the existing
`independent_randomCompletion_product`; the exceptional set is unchanged.

All three declarations use only propext, Classical.choice and Quot.sound.
-/

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- Paper: prop:AS-distance (Proposition E.12), proof component.
Two independently randomized factors recover the original finite sum away
from the same prime-square exceptions, even when their arguments share primes. -/
theorem independent_completion_transfer_finset (f g : ℕ → ℂ)
    (hfm : Multiplicative f) (hgm : Multiplicative g) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hf : OneBounded f) (hg : OneBounded g)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (S : Finset ℕ) (a b : ℕ → ℕ)
    (ha : ∀ n ∈ S, 0 < a n) (hb : ∀ n ∈ S, 0 < b n) (C : ℝ)
    (hbound : ∀ ω₁ ω₂ : P → Bool,
      ‖∑ n ∈ S, randomCompletion f P ω₁ (a n) *
        randomCompletion g P ω₂ (b n)‖ ≤ C) :
    ‖∑ n ∈ S, f (a n) * g (b n)‖ ≤ C +
      2 * ((S.filter (fun n => ¬(completionSquarefree P (a n) ∧
        completionSquarefree P (b n)))).card : ℝ) := by
  let hfbound : ∀ p ∈ P, ‖f p‖ ≤ 1 := fun p hp => hf p (hP p hp).pos
  let hgbound : ∀ p ∈ P, ‖g p‖ ≤ 1 := fun p hp => hg p (hP p hp).pos
  have hF : ∀ ω : (P → Bool) × (P → Bool), ∀ n ∈ S,
      ‖randomCompletion f P ω.1 (a n) * randomCompletion g P ω.2 (b n)‖ ≤ 1 := by
    intro ω n hn
    rw [norm_mul]
    exact mul_le_one₀ (randomCompletion_norm_le_one f hf P ω.1 _)
      (norm_nonneg _) (randomCompletion_norm_le_one g hg P ω.2 _)
  have hz : ∀ n ∈ S, ‖f (a n) * g (b n)‖ ≤ 1 := by
    intro n hn
    rw [norm_mul]
    exact mul_le_one₀ (hf _ (ha n hn)) (norm_nonneg _) (hg _ (hb n hn))
  have heq : ∀ n ∈ S, completionSquarefree P (a n) ∧ completionSquarefree P (b n) →
      complexAverage ((completionLaw f P hfbound).product (completionLaw g P hgbound))
        (fun ω => randomCompletion f P ω.1 (a n) * randomCompletion g P ω.2 (b n)) =
          f (a n) * g (b n) := by
    intro n hn hgood
    exact independent_randomCompletion_product f g hfm hgm hf1 hg1 P hP
      hfbound hgbound (ha n hn) (hb n hn) hgood.1 hgood.2
  convert finite_average_replacement_bound
    ((completionLaw f P hfbound).product (completionLaw g P hgbound)) S
    (fun ω n => randomCompletion f P ω.1 (a n) * randomCompletion g P ω.2 (b n))
    (fun n => f (a n) * g (b n))
    (fun n => completionSquarefree P (a n) ∧ completionSquarefree P (b n)) C
    hF hz heq (fun ω => hbound ω.1 ω.2) using 1
  apply congrArg (fun T : Finset ℕ => C + 2 * (T.card : ℝ))
  ext n
  simp only [Finset.mem_filter]

/-- Paper: prop:AS-distance (Proposition E.12), proof component.
Independent completion of both factors costs at most `4 * (N + h) / K`;
the two arguments remain in their original order. -/
theorem independent_completion_transfer_lower (f g : ℕ → ℂ)
    (hfm : Multiplicative f) (hgm : Multiplicative g) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hf : OneBounded f) (hg : OneBounded g)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : Finset ℕ) (N h K : ℕ) (hS : S ⊆ Ioc 0 N)
    (hK : 1 ≤ K) (hPK : ∀ p ∈ P, K < p) (C : ℝ)
    (hbound : ∀ ω₁ ω₂ : P → Bool,
      ‖∑ n ∈ S, randomCompletion f P ω₁ n *
        randomCompletion g P ω₂ (n + h)‖ ≤ C) :
    ‖∑ n ∈ S, f n * g (n + h)‖ ≤ C + 4 * ((N + h : ℕ) : ℝ) / (K : ℝ) := by
  have ha : ∀ n ∈ S, 0 < n := fun n hn => (mem_Ioc.mp (hS hn)).1
  have hb : ∀ n ∈ S, 0 < n + h := fun n hn => by have := ha n hn; omega
  have ht := independent_completion_transfer_finset f g hfm hgm hf1 hg1 hf hg P hP S
    id (fun n => n + h) ha hb C hbound
  have herr := completion_bad_count_bound P S N h K hS hK hPK
  change ‖∑ n ∈ S, f n * g (n + h)‖ ≤ C +
    2 * ((completionBadSet P S h).card : ℝ) at ht
  calc
    _ ≤ C + 2 * (2 * ((N + h : ℕ) : ℝ) / (K : ℝ)) :=
      ht.trans (add_le_add (le_refl C)
        (mul_le_mul_of_nonneg_left herr (show (0 : ℝ) ≤ 2 by norm_num)))
    _ = _ := by ring

/-- Paper: prop:AS-distance (Proposition E.12), proof component.
The progression-prefix adapter for two independent completions needs no
prime-value prescription on either original factor. -/
theorem prefix_independent_completion_transfer (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (L x : ℝ) (hL : 1 ≤ L) (h ℓ : ℕ) (b : ℤ) (C : ℝ)
    (hbound : ∀ ω₁ ω₂ : completionPrimes L → Bool,
      ‖pPrefix (randomCompletion f (completionPrimes L) ω₁)
        (randomCompletion g (completionPrimes L) ω₂) h ℓ b x‖ ≤ C) :
    ‖pPrefix f g h ℓ b x‖ ≤
      C + 4 * ((⌊x⌋₊ + h : ℕ) : ℝ) / (⌊L⌋₊ : ℝ) := by
  simp_rw [pPrefix_eq_completion_sum] at hbound ⊢
  exact independent_completion_transfer_lower f g
    (unitBoundedMultiplicative_multiplicative hf)
    (unitBoundedMultiplicative_multiplicative hg) hf.2.1 hg.2.1
    (unitBoundedMultiplicative_oneBounded hf) (unitBoundedMultiplicative_oneBounded hg)
    (completionPrimes L) (completionPrimes_prime L)
    (completionProgressionSites ℓ b x) ⌊x⌋₊ h ⌊L⌋₊ (filter_subset _ _)
    ((Nat.one_le_floor_iff L).mpr hL) (completionPrimes_above_floor L (by linarith)) C hbound

#check @independent_completion_transfer_finset
#check @independent_completion_transfer_lower
#check @prefix_independent_completion_transfer
#print axioms independent_completion_transfer_finset
#print axioms independent_completion_transfer_lower
#print axioms prefix_independent_completion_transfer

end LambertDigits.Correlation.Construction
