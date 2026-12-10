import LambertDigits.Certificates.E2CalculationMarks

/-! General valuation cutoffs and the sparse six-state product law for large
primes. Large primes with valuations below three have only marks one and three. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- Prime multiplication with a caller-specified finite valuation cutoff. -/
def e2PrimeGridFoldCap (S C : ℕ) (cap : ℕ → ℕ) (ps : List ℕ) : Fin (C + 1) → ℕ :=
  ps.foldr (fun p right => e2RoundedMul S C (e2LocalRoundedPrime S C p (cap p)) right)
    (fun u => if u.val = 1 then S else 0)

theorem e2PrimeGridFoldCap_le (S C : ℕ) (hS : 0 < S) (cap : ℕ → ℕ) (ps : List ℕ)
    (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) (hcap : ∀ p ∈ ps, cap p ≤ 64)
    (u : Fin (C + 1)) :
    e2GridWeight S C (e2PrimeGridFoldCap S C cap ps) u ≤
      e2LowerMarkMass ps.toFinset 64 u.val := by
  induction ps generalizing u with
  | nil =>
      rw [List.toFinset_nil, e2LowerMarkMass_empty]
      have hS0 : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
      simp only [e2PrimeGridFoldCap, List.foldr_nil, e2GridWeight]
      by_cases hu : u.val = 1
      · simp [hu, hS0]
      · have hu' : 1 ≠ u.val := Ne.symm hu
        simp [hu, hu']
  | cons p ps ih =>
      obtain ⟨hpnot, hndps⟩ := List.nodup_cons.mp hnd
      have hp : 0 < p := hpos p (by simp)
      have hposps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (by simp [hq])
      have hcapps : ∀ q ∈ ps, cap q ≤ 64 := fun q hq => hcap q (by simp [hq])
      have hi := ih hndps hposps hcapps
      have hleft (s : Fin (C + 1)) :
          e2GridWeight S C (e2LocalRoundedPrime S C p (cap p)) s ≤
            e2LocalPrimeMass p 64 s.val :=
        (e2LocalRoundedPrime_le S C p _ hS hp s).trans
          (e2LocalPrimeMass_mono p s.val (hcap p (by simp)))
      change e2GridWeight S C
        (e2RoundedMul S C (e2LocalRoundedPrime S C p (cap p))
          (e2PrimeGridFoldCap S C cap ps)) u ≤ _
      rw [e2RoundedMul_eq S C _ _ (e2LocalRoundedPrime_zero S C p _)]
      have hpnot' : p ∉ ps.toFinset := by simpa using hpnot
      exact (e2RoundedKernel_le_of_le S C hS (fun s c => s * c) _ _ hleft hi u).trans
        (by simpa using e2PrimeKernel_le_insert C 64 p ps.toFinset hpnot' u)

def e2FinePrimeValuationCap (p : ℕ) : ℕ := if p ≤ 2048 then 64 else 3

def e2FinePrimeGridFold (S C : ℕ) (ps : List ℕ) : Fin (C + 1) → ℕ :=
  e2PrimeGridFoldCap S C e2FinePrimeValuationCap ps

theorem e2FinePrimeGridFold_le (S C : ℕ) (hS : 0 < S) (ps : List ℕ)
    (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) (u : Fin (C + 1)) :
    e2GridWeight S C (e2FinePrimeGridFold S C ps) u ≤
      e2LowerMarkMass ps.toFinset 64 u.val := by
  apply e2PrimeGridFoldCap_le S C hS e2FinePrimeValuationCap ps hnd hpos
  intro p hp
  unfold e2FinePrimeValuationCap
  split_ifs <;> omega

/-- The two retained atoms with mark one, rounded separately. -/
def e2LargePrimeOne (S p : ℕ) : ℕ :=
  S * (p - 1) / p + S * (p - 1) / p ^ 2

/-- The valuation-two atom, whose mark is three. -/
def e2LargePrimeThree (S p : ℕ) : ℕ := S * (p - 1) / p ^ 3

/-- Previous exponent in the six coefficients of a polynomial in mark three. -/
def e2LargePrimePrev (w : Fin 6 → ℕ) (j : Fin 6) : ℕ :=
  if h : 0 < j.val then w ⟨j.val - 1, by omega⟩ else 0

/-- One sparse six-state update; all coefficients remain lower integer weights. -/
def e2LargePrimeStep (S p : ℕ) (w : Fin 6 → ℕ) (j : Fin 6) : ℕ :=
  (e2LargePrimeOne S p * w j + e2LargePrimeThree S p * e2LargePrimePrev w j) / S

/-- Sparse multiplication for a whole large-prime list. Labels are `3^j`, `j<6`. -/
def e2LargePrimeGridFold (S : ℕ) (ps : List ℕ) : Fin 6 → ℕ :=
  ps.foldr (e2LargePrimeStep S) (fun j => if j.val = 0 then S else 0)

#print axioms e2PrimeGridFoldCap_le
#print axioms e2FinePrimeGridFold_le

end LambertDigits.Certificates
