import LambertDigits.Additive.Model.Arithmetic

/-! # The higher-prime-power truncation retaining every original prime value

For bounded nonnegative prime values, the large-prime branch must be w(p).
The original prime-value-one truncation cannot be used unchanged in (i).
-/

noncomputable section
open Finset LambertDigits.Additive.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)),
the truncation required in app:additive-shift-extensions, retaining the original prime values. -/
def primePreservingTruncation (w : ℕ → ℕ) (P k n : ℕ) : ℕ :=
  n.factorization.sum (fun p v => if p ≤ P then w (p ^ min v k) else w p)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
An explicit fixed bound for the truncated prime-power values. -/
def primePreservingBound (w : ℕ → ℕ) (C P k : ℕ) : ℕ :=
  max 1 (max C ((P.primesLE ×ˢ range (k + 1)).sup (fun pj => w (pj.1 ^ pj.2))))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The truncation has its literal finite prime-power sum on every input. -/
theorem primePreservingTruncationSum (w : ℕ → ℕ) (P k n : ℕ) :
    primePreservingTruncation w P k n =
      ∑ p ∈ n.primeFactors,
        if p ≤ P then w (p ^ min (n.factorization p) k) else w p := rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The finite local construction is additive on coprime positive integers. -/
theorem primePreservingTruncationAdditive (w : ℕ → ℕ) (P k : ℕ) :
    additive (primePreservingTruncation w P k) := by
  intro m n _ _ hmn
  unfold primePreservingTruncation
  rw [Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.sum_add_index_of_disjoint
    (show Disjoint m.factorization.support n.factorization.support from
      hmn.disjoint_primeFactors) _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The prescribed truncated value at each positive prime power. -/
theorem primePreservingTruncationPrimePower (w : ℕ → ℕ) (P k : ℕ)
    {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    primePreservingTruncation w P k (p ^ v) =
      if p ≤ P then w (p ^ min v k) else w p := by
  simp only [primePreservingTruncation, Finsupp.sum, Nat.support_factorization,
    Nat.primeFactors_prime_pow (by omega : v ≠ 0) hp,
    sum_singleton, Nat.factorization_pow_self hp]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every prime value is exactly preserved, including zero and values above one. -/
theorem primePreservingTruncationPrime (w : ℕ → ℕ) (P : ℕ)
    {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    primePreservingTruncation w P k p = w p := by
  have h := primePreservingTruncationPrimePower w P k hp (v := 1) le_rfl
  simpa only [pow_one, Nat.min_eq_left hk, ite_self] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The explicit small-part bound is positive and dominates the original
prime-value bound. -/
theorem primePreservingBoundLower (w : ℕ → ℕ) (C P k : ℕ) :
    1 ≤ primePreservingBound w C P k ∧ C ≤ primePreservingBound w C P k :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _)⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
All truncated positive prime-power values have the fixed actual bound. -/
theorem primePreservingTruncationBound (w : ℕ → ℕ) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    primePreservingTruncation w P k (p ^ v) ≤ primePreservingBound w C P k := by
  rw [primePreservingTruncationPrimePower w P k hp hv]
  split_ifs with hpP
  · have hmem : (p, min v k) ∈ P.primesLE ×ˢ range (k + 1) :=
      mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hpP, hp⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right v k))⟩
    exact (Finset.le_sup (f := fun pj : ℕ × ℕ => w (pj.1 ^ pj.2)) hmem).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hC p hp).trans (primePreservingBoundLower w C P k).2

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The retained additive function has the prime-power growth bound used by
the actual phase-field co-degree proof. -/
theorem primePreservingTruncationLinearBound (w : ℕ → ℕ) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (p v : ℕ) (hp : p.Prime) (hv : 1 ≤ v) :
    primePreservingTruncation w P k (p ^ v) ≤ primePreservingBound w C P k * v :=
  (primePreservingTruncationBound w C P k hC hp hv).trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (primePreservingBound w C P k) hv)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual source value is unchanged outside the original explicit wild set. -/
theorem primePreservingTruncationAgrees {w : ℕ → ℕ} (hw : additive w)
    (P k : ℕ) {n : ℕ} (hn : n ≠ 0) (hgood : ¬LambertDigits.Binary.badType P k n) :
    w n = primePreservingTruncation w P k n := by
  rw [additive.eq_sum_primePowers hw hn, primePreservingTruncationSum]
  apply sum_congr rfl
  intro p hpn
  have hp := Nat.prime_of_mem_primeFactors hpn
  by_cases hpP : p ≤ P
  · have hval : n.factorization p ≤ k := by
      by_contra hnot
      have hpow : p ^ (k + 1) ∣ n :=
        (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)
      exact hgood (Or.inr ⟨p, Nat.mem_primesLE.mpr ⟨hpP, hp⟩, hpow⟩)
    simp only [hpP, ite_true, Nat.min_eq_left hval]
  · have hpos : 0 < n.factorization p :=
      hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpn)
    have hsmall : n.factorization p < 2 := by
      by_contra hnot
      have hpow : p ^ 2 ∣ n :=
        (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)
      exact hgood (Or.inl ⟨p, hp, Nat.lt_of_not_ge hpP, hpow⟩)
    have hval : n.factorization p = 1 := by omega
    simp only [hpP, ite_false, hval, pow_one]

end LambertDigits.Additive
