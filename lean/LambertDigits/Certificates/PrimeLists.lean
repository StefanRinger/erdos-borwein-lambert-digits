import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Enum

/-!
# Small prime-list certificates that can be checked independently

Composite numbers carry an actual divisor as witness. For a number
claimed to be prime, coprimality with the product of all small primes
suffices. The theorem uses the existing square-root bound.
-/

open Finset

namespace LambertDigits.Certificates

theorem prime_of_small_prime_product_coprime (n k A : ℕ) (hn : 2 ≤ n)
    (hsqrt : n.sqrt ≤ k)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ A) (hcop : n.Coprime A) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, ?_⟩
  intro m hm hmn hdiv
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hpk : p ≤ k := (Nat.le_of_dvd (by omega : 0 < m) hpm).trans (hmn.trans hsqrt)
  have hpn : p ∣ n := hpm.trans hdiv
  have hpA : p ∣ A := hcover p hp hpk
  have hpg : p ∣ n.gcd A := Nat.dvd_gcd hpn hpA
  rw [hcop.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

def primeWitnessValid (A n d : ℕ) : Bool :=
  if d == 0 then decide (2 ≤ n ∧ n.gcd A = 1)
  else decide (1 < d ∧ d < n ∧ n % d = 0)

theorem primeWitnessValid_sound (A n d k : ℕ)
    (hsqrt : n.sqrt ≤ k)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ A)
    (h : primeWitnessValid A n d = true) : n.Prime ↔ d = 0 := by
  by_cases hd : d = 0
  · subst d
    have hc : 2 ≤ n ∧ n.gcd A = 1 := by simpa [primeWitnessValid] using h
    exact ⟨fun _ => rfl, fun _ => prime_of_small_prime_product_coprime n k A hc.1 hsqrt hcover hc.2⟩
  · have hc : 1 < d ∧ d < n ∧ n % d = 0 := by simpa [primeWitnessValid, hd] using h
    have hnp : ¬n.Prime := by
      intro hp
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.2.2) with he | he <;> omega
    simp [hd, hnp]

def primeWitnessBlockValid (A offset : ℕ) (witnesses : List ℕ) : Bool :=
  (witnesses.zipIdx offset).all (fun z => primeWitnessValid A z.2 z.1)

theorem primeWitnessBlockValid_sound (A offset k : ℕ) (witnesses : List ℕ)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ A)
    (h : primeWitnessBlockValid A offset witnesses = true)
    {d n : ℕ} (hmem : (d,n) ∈ witnesses.zipIdx offset) (hsqrt : n.sqrt ≤ k) :
    n.Prime ↔ d = 0 := by
  exact primeWitnessValid_sound A n d k hsqrt hcover
    ((List.all_eq_true.mp h) (d,n) hmem)

/-- A supplied modular inverse replaces Euclid's recursive computation in the
closed kernel certificate. Only two divisions and one multiplication remain. -/
theorem coprime_of_inverse_witness (A n r : ℕ) (h : (A % n * r) % n = 1) :
    n.Coprime A := by
  have hgA : n.gcd A ∣ A := Nat.gcd_dvd_right n A
  have hgn : n.gcd A ∣ n := Nat.gcd_dvd_left n A
  have hmod : n.gcd A ∣ A % n := (Nat.dvd_mod_iff hgn).mpr hgA
  have hmul : n.gcd A ∣ A % n * r := dvd_mul_of_dvd_left hmod r
  have hfinal : n.gcd A ∣ (A % n * r) % n := (Nat.dvd_mod_iff hgn).mpr hmul
  rw [h] at hfinal
  exact Nat.eq_one_of_dvd_one hfinal

/-- A witness below n is a proper factor; a witness at least n encodes n plus
an inverse modulo n. This keeps one natural number per source integer. -/
def primeInverseWitnessValid (A n w : ℕ) : Bool :=
  if w < n then decide (1 < w ∧ n % w = 0)
  else decide (2 ≤ n ∧ (A % n * (w - n)) % n = 1)

theorem primeInverseWitnessValid_sound (A n w k : ℕ)
    (hsqrt : n.sqrt ≤ k)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ A)
    (h : primeInverseWitnessValid A n w = true) : n.Prime ↔ n ≤ w := by
  by_cases hw : w < n
  · have hc : 1 < w ∧ n % w = 0 := by simpa [primeInverseWitnessValid, hw] using h
    have hnp : ¬n.Prime := by
      intro hp
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.2) with he | he <;> omega
    simp [hnp, Nat.not_le.mpr hw]
  · have hc : 2 ≤ n ∧ (A % n * (w - n)) % n = 1 := by
      simpa [primeInverseWitnessValid, hw] using h
    have hp := prime_of_small_prime_product_coprime n k A hc.1 hsqrt hcover
      (coprime_of_inverse_witness A n (w - n) hc.2)
    simp [hp, Nat.le_of_not_gt hw]

def primeInverseBlockValid (A offset : ℕ) (witnesses : List ℕ) : Bool :=
  (witnesses.zipIdx offset).all (fun z => primeInverseWitnessValid A z.2 z.1)

theorem primeInverseBlockValid_sound (A offset k : ℕ) (witnesses : List ℕ)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ A)
    (h : primeInverseBlockValid A offset witnesses = true)
    {w n : ℕ} (hmem : (w,n) ∈ witnesses.zipIdx offset) (hsqrt : n.sqrt ≤ k) :
    n.Prime ↔ n ≤ w := by
  exact primeInverseWitnessValid_sound A n w k hsqrt hcover
    ((List.all_eq_true.mp h) (w,n) hmem)

#print axioms prime_of_small_prime_product_coprime
#print axioms primeWitnessBlockValid_sound
#print axioms primeInverseBlockValid_sound

end LambertDigits.Certificates
