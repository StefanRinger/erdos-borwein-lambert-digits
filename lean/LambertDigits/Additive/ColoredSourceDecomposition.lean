import LambertDigits.Additive.ColoredPrimeDecomposition
import LambertDigits.Additive.Model.TameComparisonIdentity

/-! # The literal coloured landing value at a genuine arithmetic source

The modulus, lower cutoff and upper endpoint are free parameters, so the
actual active-scale construction can be substituted directly.  All local
exceptional events are explicit valuation, square and tail-cap conditions.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Additive.Model
open scoped Classical BigOperators

namespace LambertDigits.Additive

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
small gcd part is fixed by the original arithmetic residue class. -/
theorem coloredSmallPartAtSource {Q n a : ℕ} (hmod : Nat.ModEq Q n a) (t : ℕ) :
    Nat.gcd Q (n + t) = Nat.gcd Q (a + t) := by
  rw [Nat.gcd_rec Q (n + t), Nat.gcd_rec Q (a + t)]
  congr 1
  exact hmod.add_right t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the precise
source quotient splits into the small part, the original weighted active
window and the original weighted large-prime tail.  This includes every
additive truncation retaining the original prime values. -/
theorem primePreservingQuotientDecomposition {f w : ℕ → ℕ} (hf : additive f)
    (hprime : ∀ p : ℕ, p.Prime → f p = w p)
    (C cap Q cutoff n a d : ℕ) (upper : ℝ) (T primes : Finset ℕ) (t : Offset T)
    (hQ : Q ≠ 0) (hnt : n + t.val ≠ 0) (hdQ : d ∣ Q) (hdnt : d ∣ n + t.val)
    (hmod : Nat.ModEq Q n a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ cutoff →
      (n + t.val).factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → cutoff < p → ¬ p ^ 2 ∣ n + t.val)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hrest : weightedLargePrimeCount w upper n t.val ≤ C * cap) :
    f ((n + t.val) / d) = f (Nat.gcd Q (a + t.val) / d) +
      weightedPrimeCounts w T primes n t + cappedWeightedPrimeRest w C cap upper n t.val := by
  let A := Nat.gcd Q (n + t.val)
  let q := (n + t.val) / A
  have hAM : A ∣ n + t.val := Nat.gcd_dvd_right Q (n + t.val)
  have hprod : A * q = n + t.val := Nat.mul_div_cancel' hAM
  have hdA : d ∣ A := Nat.dvd_gcd hdQ hdnt
  have hA : A ≠ 0 := (Nat.gcd_pos_of_pos_left (n + t.val) (Nat.pos_of_ne_zero hQ)).ne'
  have hq : q ≠ 0 := by
    intro h
    exact hnt (by rw [← hprod, h, mul_zero])
  have hAd : A / d ≠ 0 := by
    intro h
    apply hA
    calc
      A = d * (A / d) := (Nat.mul_div_cancel' hdA).symm
      _ = 0 := by rw [h, mul_zero]
  obtain ⟨hcop, hsf⟩ := gcd_quotient_coprime_squarefree hQ hnt honly hcap hsquare
  have hcopd : (A / d).Coprime q :=
    Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hdA) hcop
  have hdivprod : (A / d) * q = (n + t.val) / d := by
    calc
      (A / d) * q = q * (A / d) := Nat.mul_comm _ _
      _ = q * A / d := (Nat.mul_div_assoc q hdA).symm
      _ = (A * q) / d := by rw [Nat.mul_comm q A]
      _ = (n + t.val) / d := by rw [hprod]
  have hfprod : f ((n + t.val) / d) = f (A / d) + f q := by
    rw [← hdivprod]
    exact hf hAd hq hcopd
  have hqvalue : f q = weightedPrimeCounts w T primes n t +
      weightedLargePrimeCount w upper n t.val := by
    rw [primePreservingSquarefreeSum hf hprime hsf,
      gcdQuotientPrimeFactors hQ hnt honly hcap]
    exact weightedPrimeWindowSplit w T primes n t hnt hupper hwindow
  have hAeq : A = Nat.gcd Q (a + t.val) := coloredSmallPartAtSource hmod t.val
  simpa only [hqvalue, hAeq, cappedWeightedPrimeRest, min_eq_right hrest,
    Nat.add_assoc] using hfprod

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the direct
weighted decomposition for an arbitrary additive function with its own
prime values; no prime-value-one class is used. -/
theorem coloredQuotientDecomposition {w : ℕ → ℕ} (hw : additive w)
    (C cap Q cutoff n a d : ℕ) (upper : ℝ) (T primes : Finset ℕ) (t : Offset T)
    (hQ : Q ≠ 0) (hnt : n + t.val ≠ 0) (hdQ : d ∣ Q) (hdnt : d ∣ n + t.val)
    (hmod : Nat.ModEq Q n a)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ cutoff →
      (n + t.val).factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → cutoff < p → ¬ p ^ 2 ∣ n + t.val)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hrest : weightedLargePrimeCount w upper n t.val ≤ C * cap) :
    w ((n + t.val) / d) = w (Nat.gcd Q (a + t.val) / d) +
      weightedPrimeCounts w T primes n t + cappedWeightedPrimeRest w C cap upper n t.val :=
  primePreservingQuotientDecomposition hw (fun _ _ => rfl)
    C cap Q cutoff n a d upper T primes t hQ hnt hdQ hdnt hmod
    honly hcap hsquare hupper hwindow hrest

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the weighted
decomposition at the genuine ceiling-indexed source of an incidence,
including an additive prime-preserving truncation. -/
theorem primePreservingSourceDecomposition {f w : ℕ → ℕ} (hf : additive f)
    (hprime : ∀ p : ℕ, p.Prime → f p = w p)
    (C cap Q cutoff n a d j : ℕ) (upper : ℝ) (T primes : Finset ℕ) (t : Offset T)
    (hQ : Q ≠ 0) (hd : 0 < d) (hj : 1 ≤ j) (hdQ : d ∣ Q)
    (hmod : Nat.ModEq Q n a) (ht : sourceShift d a j = t.val)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ cutoff →
      (n + t.val).factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → cutoff < p → ¬ p ^ 2 ∣ n + t.val)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hrest : weightedLargePrimeCount w upper n t.val ≤ C * cap) :
    f (coverIndex d n + j) = f (Nat.gcd Q (a + t.val) / d) +
      weightedPrimeCounts w T primes n t + cappedWeightedPrimeRest w C cap upper n t.val := by
  have hsource := fixed_shifts hd hdQ hmod j
  rw [ht] at hsource
  have hnt : n + t.val ≠ 0 := by
    rw [← hsource]
    exact Nat.mul_ne_zero hd.ne' (by omega)
  have hdiv : (n + t.val) / d = coverIndex d n + j := by
    rw [← hsource, Nat.mul_div_cancel_left _ hd]
  have h := primePreservingQuotientDecomposition hf hprime
    C cap Q cutoff n a d upper T primes t hQ hnt hdQ
    ⟨coverIndex d n + j, hsource.symm⟩ hmod
    honly hcap hsquare hupper hwindow hrest
  simpa only [hdiv] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the original
additive function's actual incidence source has the coloured landing value. -/
theorem coloredSourceDecomposition {w : ℕ → ℕ} (hw : additive w)
    (C cap Q cutoff n a d j : ℕ) (upper : ℝ) (T primes : Finset ℕ) (t : Offset T)
    (hQ : Q ≠ 0) (hd : 0 < d) (hj : 1 ≤ j) (hdQ : d ∣ Q)
    (hmod : Nat.ModEq Q n a) (ht : sourceShift d a j = t.val)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ cutoff →
      (n + t.val).factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → cutoff < p → ¬ p ^ 2 ∣ n + t.val)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hrest : weightedLargePrimeCount w upper n t.val ≤ C * cap) :
    w (coverIndex d n + j) = w (Nat.gcd Q (a + t.val) / d) +
      weightedPrimeCounts w T primes n t + cappedWeightedPrimeRest w C cap upper n t.val :=
  primePreservingSourceDecomposition hw (fun _ _ => rfl)
    C cap Q cutoff n a d j upper T primes t hQ hd hj hdQ hmod ht
    honly hcap hsquare hupper hwindow hrest

end LambertDigits.Additive
