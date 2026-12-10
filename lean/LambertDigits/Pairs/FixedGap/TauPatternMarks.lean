import LambertDigits.Pairs.FixedGap.TauPattern
import LambertDigits.Pairs.FixedGap.SquareFreeAPBound

/-! # Exact odd marks on the positive CRT and squarefree event -/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), a single prescribed
repeated prime realizes its exact odd mark when every other valuation is at most one. -/
theorem oddMarkSinglePrime {n q a : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (ha : Odd a) (hv : n.factorization q=2*a-1)
    (hrest : ∀ p : ℕ, p.Prime → p ≠ q → n.factorization p ≤ 1) :
    LambertDigits.Digits.Laws.markU n=a := by
  have ha0 : a ≠ 0 := by intro h; exact Nat.not_odd_zero (h ▸ ha)
  have hav : 1 ≤ 2*a-1 := by omega
  have hqdvd : q ∣ n := by
    have h := (hq.pow_dvd_iff_le_factorization hn).mpr (hav.trans_eq hv.symm)
    simpa only [pow_one] using h
  have hqmem : q ∈ n.primeFactors := hq.mem_primeFactors hqdvd hn
  have ha2 : ¬2 ∣ a := by simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr ha
  calc
    LambertDigits.Digits.Laws.markU n = ∏ p ∈ n.primeFactors, ordCompl[2] (n.factorization p+1) :=
      LambertDigits.Digits.Laws.markU_eq_primeFactors_prod hn
    _ = ordCompl[2] (n.factorization q+1) := by
      apply prod_eq_single q
      · intro p hp hpq
        have hvp := hrest p (Nat.prime_of_mem_primeFactors hp) hpq
        have hh : n.factorization p=0 ∨ n.factorization p=1 := by omega
        rcases hh with hh | hh <;> simp [hh, Nat.prime_two.factorization_self]
      · intro hnot
        exact False.elim (hnot hqmem)
    _ = a := by
      rw [hv, Nat.sub_add_cancel (by omega : 1 ≤ 2*a)]
      simpa only [pow_one] using Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two ha2

/-- Paper: cor:single-gap (Corollary 4.7), a prime outside two and
three is at least five, including the excluded composite boundary four. -/
theorem primeOutsideTwoThree {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    4 < p := by
  have hp4 : p ≠ 4 := by intro h; subst p; norm_num at hp
  have h := hp.two_le
  omega

/-- Paper: cor:single-gap (Corollary 4.7), the actual two-site
CRT pattern together with the actual squarefree event gives odd marks
(a′,a), hence the required ratio event, with no density assumption. -/
theorem tauPatternGivesMarks {a a' n : ℕ} (ha : Odd a) (ha' : Odd a')
    (hn : n ≠ 0) (hpattern : tauLocalPattern a a' n)
    (hsquare : squareFreePairOutsideTwoThree n) :
    LambertDigits.Digits.Laws.markU n=a' ∧ LambertDigits.Digits.Laws.markU (n+1)=a := by
  have hn1 : n+1 ≠ 0 := by omega
  constructor
  · apply oddMarkSinglePrime hn Nat.prime_two ha' hpattern.1
    intro p hp hp2
    by_cases hp3 : p=3
    · subst p
      rw [Nat.factorization_eq_zero_of_not_dvd hpattern.2.2.1]
      omega
    · have hnot := (hsquare p hp (primeOutsideTwoThree hp hp2 hp3)).1
      by_contra h
      exact hnot ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))
  · apply oddMarkSinglePrime hn1 (by decide : Nat.Prime 3) ha hpattern.2.1
    intro p hp hp3
    by_cases hp2 : p=2
    · subst p
      rw [Nat.factorization_eq_zero_of_not_dvd hpattern.2.2.2]
      omega
    · have hnot := (hsquare p hp (primeOutsideTwoThree hp hp2 hp3)).2
      by_contra h
      exact hnot ((hp.pow_dvd_iff_le_factorization hn1).mpr (by omega))

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.tauPatternGivesMarks
