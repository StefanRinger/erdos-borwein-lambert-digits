/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.LocalFactors
import Mathlib.Tactic

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

/-- The local power rule at the prime divisors of t suffices for exact
dilation, even when m and t share prime factors. -/
theorem completion_local_dilation (f : ℕ → ℂ) (hfm : Multiplicative f)
    (hf1 : f 1 = 1) (t m : ℕ) (ht : 0 < t) (hm : 0 < m)
    (hlocal : ∀ p ∈ t.primeFactors, ∀ k : ℕ, f (p ^ k) = f p ^ k) :
    f (t * m) = f t * f m := by
  let S := t.primeFactors ∪ m.primeFactors
  have hexpand (n : ℕ) (hn : 0 < n) (hsub : n.primeFactors ⊆ S) :
      f n = ∏ p ∈ S, f (p ^ n.factorization p) := by
    rw [← fromPrimePowers_reconstruct f hfm hf1 hn]
    apply Finsupp.prod_of_support_subset
    · simpa only [Nat.support_factorization] using hsub
    · intro p hp
      simpa only [pow_zero] using hf1
  have htm : (t * m).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul ht.ne' hm.ne']
  rw [hexpand (t * m) (Nat.mul_pos ht hm) htm,
    hexpand t ht Finset.subset_union_left,
    hexpand m hm Finset.subset_union_right, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_mul ht.ne' hm.ne', Finsupp.add_apply]
  by_cases hpt : p ∈ t.primeFactors
  · rw [hlocal p hpt, hlocal p hpt, hlocal p hpt, pow_add]
  · have hzero : t.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hpt
    simp [hzero, hf1]

/-- The two unconjugated factors give the fixed dilation phase f(t)g(t);
the shift is scaled by the same dilation. -/
theorem completion_pair_dilation (f g : ℕ → ℂ)
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (t m h : ℕ) (ht : 0 < t) (hm : 0 < m)
    (hflocal : ∀ p ∈ t.primeFactors, ∀ k : ℕ, f (p ^ k) = f p ^ k)
    (hglocal : ∀ p ∈ t.primeFactors, ∀ k : ℕ, g (p ^ k) = g p ^ k) :
    f (t * m) * g (t * (m + h)) = (f t * g t) * (f m * g (m + h)) := by
  rw [completion_local_dilation f hfm hf1 t m ht hm hflocal,
    completion_local_dilation g hgm hg1 t (m + h) ht (by omega) hglocal]
  ring

/-- For a dilation with local prime values of modulus one, the extracted
factor has modulus one even when prime factors repeat. -/
theorem completion_local_dilation_unit (f : ℕ → ℂ) (hfm : Multiplicative f)
    (hf1 : f 1 = 1) (t : ℕ) (ht : 0 < t)
    (hlocal : ∀ p ∈ t.primeFactors, ∀ k : ℕ, f (p ^ k) = f p ^ k)
    (hunit : ∀ p ∈ t.primeFactors, ‖f p‖ = 1) : ‖f t‖ = 1 := by
  rw [← fromPrimePowers_reconstruct f hfm hf1 ht]
  unfold fromPrimePowers Finsupp.prod
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro p hp
  have hp' : p ∈ t.primeFactors := by simpa only [Nat.support_factorization] using hp
  change ‖f (p ^ t.factorization p)‖ = 1
  rw [hlocal p hp', norm_pow, hunit p hp', one_pow]

/-- The centering phase is the conjugate of the local product. Dilation
cancels it exactly, before taking any absolute value. -/
theorem completion_pair_dilation_unphased (f g : ℕ → ℂ)
    (hfm : Multiplicative f) (hgm : Multiplicative g)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (t m h : ℕ) (ht : 0 < t) (hm : 0 < m)
    (hflocal : ∀ p ∈ t.primeFactors, ∀ k : ℕ, f (p ^ k) = f p ^ k)
    (hglocal : ∀ p ∈ t.primeFactors, ∀ k : ℕ, g (p ^ k) = g p ^ k)
    (hfunit : ∀ p ∈ t.primeFactors, ‖f p‖ = 1)
    (hgunit : ∀ p ∈ t.primeFactors, ‖g p‖ = 1) :
    star (f t * g t) * (f (t * m) * g (t * (m + h))) = f m * g (m + h) := by
  have hfn := completion_local_dilation_unit f hfm hf1 t ht hflocal hfunit
  have hgn := completion_local_dilation_unit g hgm hg1 t ht hglocal hgunit
  have hphase : star (f t * g t) * (f t * g t) = 1 := by
    rw [Complex.star_def, Complex.conj_mul']
    norm_num [norm_mul, hfn, hgn]
  rw [completion_pair_dilation f g hfm hgm hf1 hg1 t m h ht hm hflocal hglocal,
    ← mul_assoc, hphase, one_mul]

end LambertDigits.Correlation.Construction
