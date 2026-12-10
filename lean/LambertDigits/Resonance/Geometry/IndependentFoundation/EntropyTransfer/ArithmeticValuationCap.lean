import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ArithmeticExcessEvents
import Mathlib.Data.Nat.Log

/-!
# The actual logarithmic valuation cap

The finite prime-power event expansion needs no externally supplied
valuation cap when the arithmetic arguments lie in a positive bounded
interval. Since 2^v_p(n)≤p^v_p(n)≤n, the common bound log_2(X) follows.
For n in (N,2N] and offset≤N the literal bound is log_2(3N).
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

theorem factorization_le_log_two {p n X : ℕ} (hp : p.Prime)
    (hn : n ≠ 0) (hX : n ≤ X) : n.factorization p ≤ Nat.log 2 X := by
  have hpow : p ^ n.factorization p ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  exact (Nat.pow_le_pow_left hp.two_le _).trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpow).trans hX)

theorem affine_dyadic_factorization_cap {p n N offset : ℕ} (hp : p.Prime)
    (hn : n ∈ Ioc N (2*N)) (hoffset : offset ≤ N) :
    (n+offset).factorization p ≤ Nat.log 2 (3*N) := by
  have hn' := mem_Ioc.mp hn
  exact factorization_le_log_two hp (by omega) (by omega)

namespace Sample

variable {Ω : Type*} (S : Sample Ω)

theorem actualExcessExpectation_eq_divisibility_sum_of_bound
    (f : Ω → ℕ) (P : Finset ℕ) (X : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hn : ∀ ω ∈ S.s, f ω ≠ 0) (hX : ∀ ω ∈ S.s, f ω ≤ X) :
    S.actualExcessExpectation f P =
      ∑ p ∈ P, ∑ r ∈ Icc 2 (Nat.log 2 X), S.arithmeticDivisibilityMass f (p^r) :=
  S.actualExcessExpectation_eq_divisibility_sum f P (Nat.log 2 X) hprime hn
    (fun ω hω p hp => factorization_le_log_two (hprime p hp) (hn ω hω) (hX ω hω))

theorem actualAffineDyadicExcessExpectation_eq_divisibility_sum
    (n : Ω → ℕ) (P : Finset ℕ) (N offset : ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hn : ∀ ω ∈ S.s, n ω ∈ Ioc N (2*N)) (hoffset : offset ≤ N) :
    S.actualExcessExpectation (fun ω => n ω+offset) P =
      ∑ p ∈ P, ∑ r ∈ Icc 2 (Nat.log 2 (3*N)),
        S.arithmeticDivisibilityMass (fun ω => n ω+offset) (p^r) := by
  apply S.actualExcessExpectation_eq_divisibility_sum
  · exact hprime
  · intro ω hω
    have hn' := mem_Ioc.mp (hn ω hω)
    omega
  · intro ω hω p hp
    exact affine_dyadic_factorization_cap (hprime p hp) (hn ω hω) hoffset

end Sample
end
end LambertDigits.Digits.Foundation.EntropyTransfer
