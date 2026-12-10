import LambertDigits.Pairs.FixedGap.TauData
import LambertDigits.Binary.FiniteEncoding
import Mathlib.Data.Nat.ModEq

/-! # A genuine fixed CRT progression for every positive odd τ ratio -/

noncomputable section
open Filter Finset
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), the exact valuation is
fixed by its nonzero prime-power residue, without a truncated surrogate. -/
theorem valuationOnPowerClass {p n e : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : Nat.ModEq (p^(e+1)) n (p^e)) : n.factorization p=e := by
  have ht := LambertDigits.Binary.FiniteEncoding.truncated_factorization_eq_of_modEq hp hn
    (pow_ne_zero _ hp.ne_zero) h
  rw [Nat.factorization_pow_self hp] at ht
  omega

/-- Paper: cor:single-gap (Corollary 4.7), the two fixed valuation
patterns realizing odd marks a′ at n and a at n+1. -/
def tauLocalPattern (a a' n : ℕ) : Prop :=
  n.factorization 2=2*a'-1 ∧ (n+1).factorization 3=2*a-1 ∧
    ¬3 ∣ n ∧ ¬2 ∣ n+1

/-- Paper: cor:single-gap (Corollary 4.7), an actual nonempty CRT
class fixes the required prime-two and prime-three pattern; its modulus
has no prime factor at least five. -/
theorem tauPatternProgression (a a' : ℕ) (ha : 1 ≤ a) (ha' : 1 ≤ a') :
    ∃ Q : ℕ, ∃ hQ : 0 < Q, ∃ s : Fin Q,
      (∀ p : ℕ, p.Prime → 4 < p → Nat.Coprime Q p) ∧
        ∀ n : ℕ, n ≠ 0 → n % Q=s.val → tauLocalPattern a a' n := by
  let e := 2*a'-1
  let f := 2*a-1
  have he : 1 ≤ e := by dsimp [e]; omega
  have hf : 1 ≤ f := by dsimp [f]; omega
  have hco : Nat.Coprime (2^(e+1)) (3^(f+1)) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  let r := Nat.chineseRemainder hco (2^e) (3^f-1)
  let Q := 2^(e+1)*3^(f+1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hr : r.val < Q := Nat.chineseRemainder_lt_mul hco _ _ (by positivity) (by positivity)
  let s : Fin Q := ⟨r.val,hr⟩
  refine ⟨Q,hQ,s,?_,?_⟩
  · intro p hp hp4
    have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have h3p : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).mpr (by omega)
    exact (h2p.pow_left (e+1)).mul_left (h3p.pow_left (f+1))
  · intro n hn hns
    have hmod : Nat.ModEq Q n r.val := by
      change n % Q=r.val % Q
      rw [Nat.mod_eq_of_lt hr]
      exact hns
    have hmod2 : Nat.ModEq (2^(e+1)) n (2^e) :=
      (hmod.of_dvd (dvd_mul_right _ _)).trans r.property.1
    have hmod3 : Nat.ModEq (3^(f+1)) n (3^f-1) :=
      (hmod.of_dvd (dvd_mul_left _ _)).trans r.property.2
    have hshift3 : Nat.ModEq (3^(f+1)) (n+1) (3^f) := by
      have hh := hmod3.add_right 1
      simpa only [Nat.sub_add_cancel (one_le_pow₀ (by decide : 1 ≤ (3 : ℕ)))] using hh
    have hv2 := valuationOnPowerClass Nat.prime_two hn hmod2
    have hv3 := valuationOnPowerClass (by decide : Nat.Prime 3) (by omega : n+1 ≠ 0) hshift3
    have hd2 : 2 ∣ n := by
      have hh := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (he.trans_eq hv2.symm)
      simpa only [pow_one] using hh
    have hd3 : 3 ∣ n+1 := by
      have hh := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega : n+1 ≠ 0)).mpr
        (hf.trans_eq hv3.symm)
      simpa only [pow_one] using hh
    refine ⟨hv2,hv3,?_,?_⟩
    · intro hdiv
      have hbad : 3 ∣ 1 := (Nat.dvd_add_iff_right hdiv).mpr hd3
      norm_num at hbad
    · intro hdiv
      have hbad : 2 ∣ 1 := (Nat.dvd_add_iff_right hd2).mpr hdiv
      norm_num at hbad

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.tauPatternProgression
