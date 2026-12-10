import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APPrimeMoments
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APSmallPrimeTails
import Mathlib.Data.Int.ModEq

/-!
# Signed shifts of the existing arithmetic progression sample

Only the shift representative changes. Every divisibility probability
is reduced to the already proved AP/CRT estimate, including prime powers
which share small factors with the progression modulus.
-/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

def signedArithmeticValue (n : ℕ) (t : ℤ) : ℕ := ((n : ℤ) + t).toNat

def signedRemainderRepresentative (q : ℕ) (t : ℤ) : ℕ := (t % (q : ℤ)).toNat

theorem signed_arithmetic_value_cast {n : ℕ} {t : ℤ}
    (h : 0 ≤ (n : ℤ) + t) :
    (signedArithmeticValue n t : ℤ) = (n : ℤ) + t :=
  Int.toNat_of_nonneg h

theorem signed_remainder_representative_mod_eq {q : ℕ} (hq : 0 < q) (t : ℤ) :
    Int.ModEq (q : ℤ) (signedRemainderRepresentative q t : ℤ) t := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [signedRemainderRepresentative, Int.toNat_of_nonneg (Int.emod_nonneg _ hqz)]
  exact Int.mod_modEq _ _

theorem signed_arithmetic_value_mod_eq {q n : ℕ} (hq : 0 < q)
    (t : ℤ) (hn : 0 ≤ (n : ℤ) + t) :
    Nat.ModEq q (signedArithmeticValue n t) (n + signedRemainderRepresentative q t) := by
  apply Int.natCast_modEq_iff.mp
  rw [signed_arithmetic_value_cast hn, Nat.cast_add]
  exact ((signed_remainder_representative_mod_eq hq t).add_left (n : ℤ)).symm

theorem signed_arithmetic_value_dvd_iff {q n : ℕ} (hq : 0 < q)
    (t : ℤ) (hn : 0 ≤ (n : ℤ) + t) :
    q ∣ signedArithmeticValue n t ↔ q ∣ n + signedRemainderRepresentative q t :=
  (signed_arithmetic_value_mod_eq hq t hn).dvd_iff dvd_rfl

theorem signed_arithmetic_value_residue_class_add {N Q s n : ℕ}
    (hQ : 0 < Q) (hn : n ∈ apClass N Q s) (t : ℤ)
    (hnt : 0 ≤ (n : ℤ) + t) :
    Nat.ModEq Q (signedArithmeticValue n t) (s + signedRemainderRepresentative Q t) :=
  (signed_arithmetic_value_mod_eq hQ t hnt).trans
    (((mem_filter.mp hn).2 : Nat.ModEq Q n s).add_right _)

theorem signed_arithmetic_value_ap_class_add {N Q s n : ℕ}
    (hQ : 0 < Q) (hn : n ∈ apClass N Q s) (t : ℤ)
    (hnt : 2 ≤ (n : ℤ) + t) :
    signedArithmeticValue n t ∈
      apClass (signedArithmeticValue n t - 1) Q (s + signedRemainderRepresentative Q t) := by
  have hnon : 0 ≤ (n : ℤ) + t := by omega
  have htwo : 2 ≤ signedArithmeticValue n t := by
    have hc := signed_arithmetic_value_cast hnon
    omega
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,
    signed_arithmetic_value_residue_class_add hQ hn t hnon⟩

theorem signed_arithmetic_value_residue_class {N Q s n : ℕ}
    (hQ : 0 < Q) (hn : n ∈ apClass N Q s) (t : ℤ)
    (hnt : 0 ≤ (n : ℤ) + t) :
    Nat.ModEq Q (signedArithmeticValue n t)
      (signedRemainderRepresentative Q ((s : ℤ) + t)) := by
  apply Int.natCast_modEq_iff.mp
  rw [signed_arithmetic_value_cast hnt]
  have hm : Int.ModEq (Q : ℤ) (n : ℤ) (s : ℤ) :=
    Int.natCast_modEq_iff.mpr (mem_filter.mp hn).2
  exact (hm.add_right t).trans (signed_remainder_representative_mod_eq hQ _).symm

theorem signed_arithmetic_value_ap_class {N Q s n : ℕ}
    (hQ : 0 < Q) (hn : n ∈ apClass N Q s) (t : ℤ)
    (hnt : 2 ≤ (n : ℤ) + t) :
    signedArithmeticValue n t ∈
      apClass (signedArithmeticValue n t - 1) Q
        (signedRemainderRepresentative Q ((s : ℤ) + t)) := by
  have hnon : 0 ≤ (n : ℤ) + t := by omega
  have htwo : 2 ≤ signedArithmeticValue n t := by
    have hc := signed_arithmetic_value_cast hnon
    omega
  apply mem_filter.mpr
  exact ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,
    signed_arithmetic_value_residue_class hQ hn t hnon⟩

theorem ap_signed_divisibility_mass_eq {N Q q : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hq : 0 < q) (s : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 ≤ (n : ℤ) + t) :
    (apSample N Q s hQ hN).arithmeticDivisibilityMass
      (fun n => signedArithmeticValue n t) q =
    (apSample N Q s hQ hN).arithmeticDivisibilityMass
      (fun n => n + signedRemainderRepresentative q t) q := by
  rw [Sample.arithmeticDivisibilityMass_eq_indicator,
    Sample.arithmeticDivisibilityMass_eq_indicator]
  unfold Sample.expectation
  apply sum_congr rfl
  intro n hn
  simp only [signed_arithmetic_value_dvd_iff hq t (hnt n hn)]

theorem ap_signed_divisibility_mass_le {N Q q : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hq : 0 < q) (s : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 ≤ (n : ℤ) + t) :
    (apSample N Q s hQ hN).arithmeticDivisibilityMass
      (fun n => signedArithmeticValue n t) q ≤
      (Nat.gcd Q q : ℝ) / q + 2 / (apClass N Q s).card := by
  rw [ap_signed_divisibility_mass_eq hQ hN hq s t hnt]
  exact apSample_arithmeticDivisibilityMass_le hQ hN hq _ _

theorem ap_signed_divisibility_mass_le_of_coprime {N Q q : ℕ}
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hq : 0 < q)
    (hcop : Nat.Coprime Q q) (s : ℕ) (t : ℤ)
    (hnt : ∀ n ∈ apClass N Q s, 0 ≤ (n : ℤ) + t) :
    (apSample N Q s hQ hN).arithmeticDivisibilityMass
      (fun n => signedArithmeticValue n t) q ≤
      1 / (q : ℝ) + 2 / (apClass N Q s).card := by
  simpa only [hcop.gcd_eq_one, Nat.cast_one] using
    ap_signed_divisibility_mass_le hQ hN hq s t hnt

#print axioms ap_signed_divisibility_mass_le

end LambertDigits.Pisot.Transfer
