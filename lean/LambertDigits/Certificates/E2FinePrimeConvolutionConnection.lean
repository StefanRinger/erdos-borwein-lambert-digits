import LambertDigits.Certificates.E2FinePrimeConvolutionSparse

/-! Lift the six sparse coefficients and then insert the remaining small primes. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- Place the six sparse coefficients at the six labels `3^j`. -/
def e2LargePrimeLift (C : ℕ) (w : Fin 6 → ℕ) (u : Fin (C + 1)) : ℕ :=
  ∑ j : Fin 6, if 3 ^ j.val = u.val then w j else 0

theorem e2LargePrimeLift_le (S C : ℕ) (B : Finset ℕ) (w : Fin 6 → ℕ)
    (hw : ∀ j : Fin 6, e2GridWeight S 5 w j ≤ e2LowerMarkMass B 64 (3 ^ j.val))
    (u : Fin (C + 1)) :
    e2GridWeight S C (e2LargePrimeLift C w) u ≤ e2LowerMarkMass B 64 u.val := by
  classical
  by_cases hu : ∃ j : Fin 6, 3 ^ j.val = u.val
  · obtain ⟨j, hj⟩ := hu
    have hi (i : Fin 6) : 3 ^ i.val = u.val ↔ i = j := by
      constructor
      · intro h
        exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 3) (h.trans hj.symm))
      · rintro rfl
        exact hj
    have heq : e2LargePrimeLift C w u = w j := by simp [e2LargePrimeLift, hi]
    simpa only [e2GridWeight, heq, hj] using hw j
  · have hi : ∀ j : Fin 6, 3 ^ j.val ≠ u.val := by simpa using hu
    have heq : e2LargePrimeLift C w u = 0 := by simp [e2LargePrimeLift, hi]
    simpa only [e2GridWeight, heq, Nat.cast_zero, zero_div] using e2LowerMarkMass_nonneg B 64 u.val

/-- Prime insertion starting from a previously certified positive weight. -/
def e2PrimeGridFoldFrom (S C : ℕ) (cap : ℕ → ℕ) (ps : List ℕ)
    (initial : Fin (C + 1) → ℕ) : Fin (C + 1) → ℕ :=
  ps.foldr (fun p right => e2RoundedMul S C (e2LocalRoundedPrime S C p (cap p)) right) initial

theorem e2PrimeGridFoldFrom_le (S C : ℕ) (hS : 0 < S) (cap : ℕ → ℕ)
    (B : Finset ℕ) (initial : Fin (C + 1) → ℕ)
    (hinit : ∀ u, e2GridWeight S C initial u ≤ e2LowerMarkMass B 64 u.val)
    (ps : List ℕ) (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p)
    (hcap : ∀ p ∈ ps, cap p ≤ 64) (hdis : ∀ p ∈ ps, p ∉ B) (u : Fin (C + 1)) :
    e2GridWeight S C (e2PrimeGridFoldFrom S C cap ps initial) u ≤
      e2LowerMarkMass (ps.toFinset ∪ B) 64 u.val := by
  induction ps generalizing u with
  | nil => simpa [e2PrimeGridFoldFrom] using hinit u
  | cons p ps ih =>
      obtain ⟨hpnot, hndps⟩ := List.nodup_cons.mp hnd
      have hp : 0 < p := hpos p (by simp)
      have hposps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (by simp [hq])
      have hcapps : ∀ q ∈ ps, cap q ≤ 64 := fun q hq => hcap q (by simp [hq])
      have hdisps : ∀ q ∈ ps, q ∉ B := fun q hq => hdis q (by simp [hq])
      have hi := ih hndps hposps hcapps hdisps
      have hleft (s : Fin (C + 1)) :
          e2GridWeight S C (e2LocalRoundedPrime S C p (cap p)) s ≤
            e2LocalPrimeMass p 64 s.val :=
        (e2LocalRoundedPrime_le S C p _ hS hp s).trans
          (e2LocalPrimeMass_mono p s.val (hcap p (by simp)))
      change e2GridWeight S C
        (e2RoundedMul S C (e2LocalRoundedPrime S C p (cap p))
          (e2PrimeGridFoldFrom S C cap ps initial)) u ≤ _
      rw [e2RoundedMul_eq S C _ _ (e2LocalRoundedPrime_zero S C p _)]
      have hpB : p ∉ B := hdis p (by simp)
      have hpnot' : p ∉ ps.toFinset ∪ B := by simp [hpnot, hpB]
      exact (e2RoundedKernel_le_of_le S C hS (fun s c => s * c) _ _ hleft hi u).trans
        (by simpa using e2PrimeKernel_le_insert C 64 p (ps.toFinset ∪ B) hpnot' u)

/-- Complete sparse large-prime initialization followed by the 64-valuation
small-prime updates. Every discarded state or rounding remains missing mass. -/
def e2SplitPrimeGrid (S C : ℕ) (small large : List ℕ) : Fin (C + 1) → ℕ :=
  e2PrimeGridFoldFrom S C (fun _ => 64) small
    (e2LargePrimeLift C (e2LargePrimeGridFold S large))

theorem e2SplitPrimeGrid_le (S C : ℕ) (hS : 0 < S) (small large : List ℕ)
    (hsmall : small.Nodup) (hlarge : large.Nodup)
    (hsmallpos : ∀ p ∈ small, 0 < p) (hlargepos : ∀ p ∈ large, 0 < p)
    (hdis : ∀ p ∈ small, p ∉ large) (u : Fin (C + 1)) :
    e2GridWeight S C (e2SplitPrimeGrid S C small large) u ≤
      e2LowerMarkMass (small.toFinset ∪ large.toFinset) 64 u.val := by
  apply e2PrimeGridFoldFrom_le S C hS (fun _ => 64) large.toFinset
    (e2LargePrimeLift C (e2LargePrimeGridFold S large))
  · intro a
    exact e2LargePrimeLift_le S C large.toFinset _
      (e2LargePrimeGridFold_le S hS large hlarge hlargepos) a
  · exact hsmall
  · exact hsmallpos
  · intro p hp
    exact le_rfl
  · intro p hp
    simpa using hdis p hp

#print axioms e2LargePrimeLift_le
#print axioms e2PrimeGridFoldFrom_le
#print axioms e2SplitPrimeGrid_le

end LambertDigits.Certificates
