import LambertDigits.Additive.ColoredSourceDecomposition
import LambertDigits.Additive.PrimePreservingTruncation

/-! # The fixed gcd wild filter certifies the original arithmetic source -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact capped valuations and the actual large-square exclusion make a good gcd quotient certify the genuine source quotient. -/
theorem nonwildSourceOfCappedGood {Q M cutoff P k d : ℕ}
    (hQ : Q ≠ 0) (hM : M ≠ 0) (hd : 0 < d) (hdQ : d ∣ Q) (hdM : d ∣ M)
    (hP : P ≤ cutoff)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ cutoff → M.factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → cutoff < p → ¬p^2 ∣ M)
    (hgood : ¬LambertDigits.Binary.badType P k (Nat.gcd Q M/d)) :
    ¬LambertDigits.Binary.badType P k (M/d) := by
  have hdA : d ∣ Nat.gcd Q M := Nat.dvd_gcd hdQ hdM
  have hA : 0 < Nat.gcd Q M := Nat.gcd_pos_of_pos_left M (Nat.pos_of_ne_zero hQ)
  have hquotA : Nat.gcd Q M/d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hA hdA) hd).ne'
  have hquotM : M/d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdM) hd).ne'
  have hfac (p : ℕ) (hp : p.Prime) (hpP : p ≤ cutoff) :
      (Nat.gcd Q M/d).factorization p = (M/d).factorization p := by
    rw [Nat.factorization_div hdA,Finsupp.tsub_apply,
      Nat.factorization_gcd hQ hM,Finsupp.inf_apply,min_eq_right (hcap p hp hpP),
      Nat.factorization_div hdM,Finsupp.tsub_apply]
  have hpow (p e : ℕ) (hp : p.Prime) (hpP : p ≤ cutoff) (h : p^e ∣ M/d) :
      p^e ∣ Nat.gcd Q M/d := by
    apply (hp.pow_dvd_iff_le_factorization hquotA).mpr
    rw [hfac p hp hpP]
    exact (hp.pow_dvd_iff_le_factorization hquotM).mp h
  intro hwild
  rcases hwild with ⟨p,hp,hPlt,hdiv⟩ | ⟨p,hp,hdiv⟩
  · by_cases hpP : p ≤ cutoff
    · exact hgood (Or.inl ⟨p,hp,hPlt,hpow p 2 hp hpP hdiv⟩)
    · exact hsquare p hp (lt_of_not_ge hpP) (hdiv.trans (Nat.div_dvd_of_dvd hdM))
  · have hpprime := (Nat.mem_primesLE.mp hp).2
    have hpP := (Nat.mem_primesLE.mp hp).1.trans hP
    exact hgood (Or.inr ⟨p,hp,hpow p (k+1) hpprime hpP hdiv⟩)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the fixed class-and-cell wild filter implies true nonwildness of its unchanged ceiling source on the actual arithmetic good event. -/
theorem nonwildCeilingSourceOfCappedGood {Q cutoff P k n a d j t : ℕ}
    (hQ : Q ≠ 0) (hd : 0 < d) (hj : 1 ≤ j) (hdQ : d ∣ Q)
    (hmod : Nat.ModEq Q n a) (ht : sourceShift d a j=t) (hP : P ≤ cutoff)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ cutoff → (n+t).factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → cutoff < p → ¬p^2 ∣ n+t)
    (hgood : ¬LambertDigits.Binary.badType P k (Nat.gcd Q (a+t)/d)) :
    ¬LambertDigits.Binary.badType P k (coverIndex d n+j) := by
  have hsource := fixed_shifts hd hdQ hmod j
  rw [ht] at hsource
  have hnt : n+t ≠ 0 := by
    rw [←hsource]
    exact Nat.mul_ne_zero hd.ne' (by omega)
  have hdnt : d ∣ n+t := ⟨coverIndex d n+j,hsource.symm⟩
  have hgood' : ¬LambertDigits.Binary.badType P k (Nat.gcd Q (n+t)/d) := by
    rwa [coloredSmallPartAtSource hmod t]
  have h := nonwildSourceOfCappedGood hQ hnt hd hdQ hdnt hP hcap hsquare hgood'
  have he : (n+t)/d=coverIndex d n+j := by rw [←hsource,Nat.mul_div_cancel_left _ hd]
  rwa [he] at h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every wild-filter-retained original source has exactly its prime-preserving truncated value on the genuine arithmetic comparison event. -/
theorem originalSourceAgreesAfterCappedFilter {w : ℕ → ℕ} (hw : additive w)
    {Q cutoff P k n a d j t : ℕ} (hQ : Q ≠ 0) (hd : 0 < d) (hj : 1 ≤ j)
    (hdQ : d ∣ Q) (hmod : Nat.ModEq Q n a) (ht : sourceShift d a j=t) (hP : P ≤ cutoff)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ cutoff → (n+t).factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → cutoff < p → ¬p^2 ∣ n+t)
    (hgood : ¬LambertDigits.Binary.badType P k (Nat.gcd Q (a+t)/d)) :
    w (coverIndex d n+j)=primePreservingTruncation w P k (coverIndex d n+j) :=
  primePreservingTruncationAgrees hw P k (by omega)
    (nonwildCeilingSourceOfCappedGood hQ hd hj hdQ hmod ht hP hcap hsquare hgood)

end LambertDigits.Additive
#print axioms LambertDigits.Additive.nonwildCeilingSourceOfCappedGood
#print axioms LambertDigits.Additive.originalSourceAgreesAfterCappedFilter
