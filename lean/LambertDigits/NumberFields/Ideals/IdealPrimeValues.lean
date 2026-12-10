import LambertDigits.Applications.Classical.IdealsEulerLog
import LambertDigits.MultiValue.Model.Class
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Actual prime values of ideal-divisor coefficients

the active values are the integers from two to the
degree plus one. Empty classes are allowed. The class with value `b+2`
consists of unramified rational primes with exactly `b+1` ideals of norm
`p`. The finite exceptional set retains the actual ramified factors.
-/

noncomputable section
open Finset Filter LambertDigits.Applications.Classical
open scoped BigOperators NumberField Classical Topology
universe u

namespace LambertDigits.NumberFields.Ideals

/-- Exact weight one selects precisely one coordinate whose weight is one. -/
def weightedVectorsEQOneEquiv {h : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) :
    {i : Fin h // f i = 1} ≃ WeightedVectorsEQ f 1 :=
  Equiv.ofBijective
    (fun i => ⟨fun j => if j = i.1 then 1 else 0, by
      simp [mul_ite, i.2]⟩)
    (by
      constructor
      · intro i j hij
        apply Subtype.ext
        by_contra hne
        have he := congrArg (fun z : WeightedVectorsEQ f 1 => z.1 i.1) hij
        change (if i.1 = i.1 then 1 else 0 : ℕ) =
          (if i.1 = j.1 then 1 else 0 : ℕ) at he
        have hbad : (1 : ℕ) = 0 := by simpa [hne] using he
        omega
      · intro e
        let F : Fin h →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (fun i => f i * e.1 i)
        have hsum : F.sum (fun _ n => n) = 1 := by
          rw [Finsupp.sum_fintype]
          · exact e.2
          · intro i
            rfl
        obtain ⟨i, hi⟩ := (Finsupp.sum_eq_one_iff F).mp hsum
        have heq (j : Fin h) : f j * e.1 j = if j = i then 1 else 0 := by
          have hh := congrArg (fun z : Fin h →₀ ℕ => z j) hi
          change f j * e.1 j = (Finsupp.single i 1) j at hh
          simpa only [Finsupp.single_apply, eq_comm] using hh
        have hone : f i * e.1 i = 1 := by simpa using heq i
        have hfi : f i = 1 := by
          have h1 := Nat.eq_one_of_mul_eq_one_left hone
          have h2 := Nat.eq_one_of_mul_eq_one_right hone
          omega
        have hei : e.1 i = 1 := by
          have h1 := Nat.eq_one_of_mul_eq_one_left hone
          have h2 := Nat.eq_one_of_mul_eq_one_right hone
          omega
        refine ⟨⟨i, hfi⟩, ?_⟩
        apply Subtype.ext
        funext j
        by_cases hji : j = i
        · subst j
          simpa using hei.symm
        · have hz : e.1 j = 0 := by
            have hh : f j * e.1 j = 0 := by simpa only [if_neg hji] using heq j
            exact (Nat.mul_eq_zero.mp hh).resolve_left (Nat.ne_of_gt (hf j))
          simp only [if_neg hji, hz])

/-- The literal exact-weight count at one is the number of degree-one coordinates. -/
theorem weightedExactVectorCount_one {h : ℕ} (f : Fin h → ℕ)
    (hf : ∀ i, 0 < f i) :
    weightedExactVectorCount f 1 = (univ.filter (fun i => f i = 1)).card := by
  rw [weightedExactVectorCount,
    Nat.card_congr (weightedVectorsEQOneEquiv f hf).symm,
    Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

variable (K : Type u) [Field K] [NumberField K]

/-- The number of ideals of prime norm is the number of residue degrees equal to one. -/
theorem idealNormCount_prime_eq_card {p : ℕ} (hp : p.Prime) :
    idealNormCount K p =
      (univ.filter (fun i : Fin (idealPrimeNumber K p) =>
        idealPrimeWeights K p i = 1)).card := by
  simpa only [pow_one] using
    (idealNormCount_prime_pow_eq_weightedExactVectorCount K hp 1).trans
      (weightedExactVectorCount_one (idealPrimeWeights K p) (idealPrimeWeights_pos K p))

/-- Actual ideals of norm `p` are counted by the degree-one prime ideals above `p`. -/
theorem idealNormCount_prime_eq_card_degreeOne {p : ℕ} (hp : p.Prime) :
    idealNormCount K p =
      Nat.card {P : IdealPrimesAbove K p // P.val.inertiaDeg ℤ = 1} := by
  have hcard : idealNormCount K p =
      Nat.card {i : Fin (idealPrimeNumber K p) // idealPrimeWeights K p i = 1} := by
    rw [idealNormCount_prime_eq_card K hp, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hcard]
  apply Nat.card_congr
  exact (idealPrimeEnumeration K p).subtypeEquiv (fun _ => Iff.rfl)

/-- The first local Euler-log term uses the actual prime ideal count, also at ramified primes. -/
theorem idealLocalFirstTerm_eq (p : ℕ) (hp : p.Prime) (s : ℝ) :
    idealLocalFirstTerm K s p = (idealNormCount K p : ℝ) * (p : ℝ) ^ (-s) := by
  rw [idealNormCount_prime_eq_card K hp]
  simp only [idealLocalFirstTerm, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]

/-- No prime norm has more ideals than the absolute degree. -/
theorem idealNormCount_prime_le_degree {p : ℕ} (hp : p.Prime) :
    idealNormCount K p ≤ Module.finrank ℚ K := by
  rw [idealNormCount_prime_eq_card K hp]
  apply (Finset.card_filter_le _ _).trans
  simpa only [Finset.card_univ, Fintype.card_fin] using idealPrimeNumber_le_degree K hp

/-- The divisor coefficient at a prime is one plus the actual norm count. -/
theorem idealDivisorCount_prime {p : ℕ} (hp : p.Prime) :
    idealDivisorCount K p = 1 + idealNormCount K p := by
  simpa only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, idealNormCount_one] using idealDivisorCount_prime_pow K hp 1

/-- the finite list of possible active values.
-/
def idealPrimeValue (b : Fin (Module.finrank ℚ K)) : ℕ := b.val + 2

/-- the genuine unramified prime class with this value.
-/
def idealPrimeClass (b : Fin (Module.finrank ℚ K)) : Set ℕ :=
  {p | p.Prime ∧ p ∉ idealRamifiedPrimes K ∧ idealNormCount K p = b.val + 1}

/-- The union of the genuine active classes, excluding only the finite ramified set. -/
def idealActivePrimes : Set ℕ :=
  {p | p.Prime ∧ p ∉ idealRamifiedPrimes K ∧ 0 < idealNormCount K p}

theorem idealPrimeClass_prime (b : Fin (Module.finrank ℚ K)) :
    ∀ p ∈ idealPrimeClass K b, p.Prime := fun _ hp => hp.1

theorem idealPrimeClass_pairwise :
    Pairwise (fun b c => Disjoint (idealPrimeClass K b) (idealPrimeClass K c)) := by
  intro b c hbc
  apply Set.disjoint_left.mpr
  intro p hpb hpc
  apply hbc
  apply Fin.ext
  have hb := hpb.2.2
  have hc := hpc.2.2
  omega

theorem activePrimes_idealPrimeClass :
    LambertDigits.MultiValue.Model.activePrimes (idealPrimeClass K) = idealActivePrimes K := by
  ext p
  constructor
  · rintro ⟨b, hp, hnot, heq⟩
    exact ⟨hp, hnot, by omega⟩
  · rintro ⟨hp, hnot, hpos⟩
    have hle := idealNormCount_prime_le_degree K hp
    refine ⟨⟨idealNormCount K p - 1, by omega⟩, hp, hnot, ?_⟩
    dsimp
    omega

end LambertDigits.NumberFields.Ideals
