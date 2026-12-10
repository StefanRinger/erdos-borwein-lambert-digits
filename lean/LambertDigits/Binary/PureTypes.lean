import LambertDigits.Binary.TypeAggregation
import LambertDigits.Binary.TypeWeight
import LambertDigits.Binary.ProxyIdentity
import Mathlib.Data.Int.ModEq

/-! # Pure local data as functions of the actual type

The integer correction `typePureDelta` removes precisely the ordinary
first-power contribution. Thus both the pure unit mark and its source phase
are functions of the countable type retained.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary

def typePureExponent {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (T : LocalType) : ℕ :=
  (∑ p ∈ d.S₀, s.e p (T.1 p)) +
    ∑ p ∈ T.1.support \ d.S₀, if 2 ≤ T.1 p then s.e p (T.1 p) else 0

def typePureUnit {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (T : LocalType) : ℤ :=
  (∏ p ∈ d.S₀, s.u p (T.1 p)) *
    ∏ p ∈ T.1.support \ d.S₀, if 2 ≤ T.1 p then s.u p (T.1 p) else 1

def typePureDelta {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (T : LocalType) : ℤ :=
  (typePureExponent s T : ℤ) - (t * typeDenominatorExponent d T : ℕ)

theorem typeNumerator_eq_power_mul_pureUnit {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (T : LocalType) (hprime : ∀ p ∈ T.1.support, Nat.Prime p) :
    typeNumerator d T = (c : ℤ) ^ typePureExponent s T * typePureUnit s T := by
  calc
    _ = (∏ p ∈ d.S₀, (c : ℤ) ^ s.e p (T.1 p) * s.u p (T.1 p)) *
        ∏ p ∈ T.1.support \ d.S₀,
          (c : ℤ) ^ (if 2 ≤ T.1 p then s.e p (T.1 p) else 0) *
            (if 2 ≤ T.1 p then s.u p (T.1 p) else 1) := by
      unfold typeNumerator
      congr 1
      · apply prod_congr rfl
        intro p hp
        simpa only [GeneralLocalData.localFactor, hp, ↓reduceIte] using
          s.factor p (d.S₀_prime p hp) (T.1 p)
      · apply prod_congr rfl
        intro p hp
        by_cases hv : 2 ≤ T.1 p
        · simp only [hv, ↓reduceIte]
          simpa only [GeneralLocalData.localFactor, (mem_sdiff.mp hp).2, ↓reduceIte] using
            s.factor p (hprime p (mem_sdiff.mp hp).1) (T.1 p)
        · simp only [hv, ↓reduceIte, pow_zero, mul_one]
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
      unfold typePureExponent typePureUnit
      rw [pow_add]
      ring

theorem typeWeight_eq_power_mul_pureUnit {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (hc : 2 ≤ c) (T : LocalType)
    (hprime : ∀ p ∈ T.1.support, Nat.Prime p) :
    typeWeight d T = (c : ℚ) ^ typePureDelta s T * (typePureUnit s T : ℚ) := by
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  rw [typeWeight_eq_numerator_div, typeNumerator_eq_power_mul_pureUnit s T hprime]
  push_cast
  rw [typePureDelta, zpow_sub₀ hc0, zpow_natCast, zpow_natCast, ← pow_mul]
  ring

theorem typeDenominatorExponent_source_eq {a : ℕ} (d : GeneralLocalData a) (q n : ℕ) :
    typeDenominatorExponent d (sourceType d q n) =
      (∑ p ∈ d.S₀, if n.factorization p = 0 then 0 else 1) +
        ∑ p ∈ n.factorization.support \ d.S₀, if 2 ≤ n.factorization p then 1 else 0 := by
  unfold typeDenominatorExponent
  congr 1
  · apply sum_congr rfl
    intro p hp
    rw [sourceType_apply_exceptional d q n hp]
  · rw [sourceType_ordinary_support, sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hv : 2 ≤ n.factorization p
    · simp only [hv, ↓reduceIte, sourceType_apply_repeated d q n hv]
    · simp only [hv, ↓reduceIte]

theorem typePureExponent_source_eq {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (q n : ℕ) :
    typePureExponent s (sourceType d q n) =
      (∑ p ∈ d.S₀, s.e p (n.factorization p)) +
        ∑ p ∈ n.factorization.support \ d.S₀,
          if 2 ≤ n.factorization p then s.e p (n.factorization p) else 0 := by
  unfold typePureExponent
  congr 1
  · apply sum_congr rfl
    intro p hp
    rw [sourceType_apply_exceptional d q n hp]
  · rw [sourceType_ordinary_support, sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hv : 2 ≤ n.factorization p
    · simp only [hv, ↓reduceIte, sourceType_apply_repeated d q n hv]
    · simp only [hv, ↓reduceIte]

theorem typePureUnit_source_eq {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (q n : ℕ) :
    typePureUnit s (sourceType d q n) = s.unitMark n := by
  unfold typePureUnit PureLocalData.unitMark
  congr 1
  · apply prod_congr rfl
    intro p hp
    rw [sourceType_apply_exceptional d q n hp]
  · rw [sourceType_ordinary_support, prod_filter]
    apply prod_congr rfl
    intro p hp
    by_cases hv : 2 ≤ n.factorization p
    · simp only [hv, ↓reduceIte, sourceType_apply_repeated d q n hv]
    · have hvne := Finsupp.mem_support_iff.mp (mem_sdiff.mp hp).1
      have hv1 : n.factorization p = 1 := by omega
      have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors
        (by simpa only [Nat.support_factorization] using (mem_sdiff.mp hp).1)
      simp only [hv, ↓reduceIte, hv1]
      exact (s.ordinary_one p hprime (mem_sdiff.mp hp).2).2.symm

/-- The exact integer correction of the pure exponent on an actual source. -/
theorem typePureDelta_source_eq {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (q n : ℕ) :
    typePureDelta s (sourceType d q n) =
      (s.exponent n : ℤ) - (t : ℤ) * n.factorization.support.card := by
  let V := n.factorization.support \ d.S₀
  have hpoint (p : ℕ) (hp : p ∈ V) :
      s.e p (n.factorization p) + t * (if 2 ≤ n.factorization p then 1 else 0) =
        (if 2 ≤ n.factorization p then s.e p (n.factorization p) else 0) + t := by
    by_cases hv : 2 ≤ n.factorization p
    · simp only [hv, ↓reduceIte, mul_one]
    · have hvne := Finsupp.mem_support_iff.mp (mem_sdiff.mp hp).1
      have hv1 : n.factorization p = 1 := by omega
      have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors
        (by simpa only [Nat.support_factorization] using (mem_sdiff.mp hp).1)
      simpa [hv1] using (s.ordinary_one p hprime (mem_sdiff.mp hp).2).1
  have hsum : (∑ p ∈ V, s.e p (n.factorization p)) +
      t * (∑ p ∈ V, if 2 ≤ n.factorization p then 1 else 0) =
        (∑ p ∈ V, if 2 ≤ n.factorization p then s.e p (n.factorization p) else 0) +
          t * V.card := by
    calc
      _ = ∑ p ∈ V, (s.e p (n.factorization p) + t *
          (if 2 ≤ n.factorization p then 1 else 0)) := by rw [sum_add_distrib, mul_sum]
      _ = ∑ p ∈ V, ((if 2 ≤ n.factorization p then s.e p (n.factorization p) else 0) + t) :=
        sum_congr rfl hpoint
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]; ring
  have hsumZ := congrArg (fun v : ℕ => (v : ℤ)) hsum
  push_cast at hsumZ
  have hcard : n.factorization.support.card = (n.factorization.support ∩ d.S₀).card + V.card :=
    (card_inter_add_card_sdiff _ _).symm
  rw [typePureDelta, typePureExponent_source_eq, typeDenominatorExponent_source_eq,
    exceptional_denominator_count, PureLocalData.exponent, hcard]
  push_cast
  dsimp [V] at hsumZ ⊢
  nlinarith

/-- Multiplication by `r` turns the source residue modulo `t/gcd(r,t)`
into its exact residue modulo `t`. -/
theorem dvd_mul_phasePeriod (r t : ℕ) : t ∣ r * phasePeriod r t := by
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_left r t
  refine ⟨v, ?_⟩
  unfold phasePeriod
  calc
    _ = (Nat.gcd r t * v) * (t / Nat.gcd r t) :=
      congrArg (fun x => x * (t / Nat.gcd r t)) hv
    _ = v * (Nat.gcd r t * (t / Nat.gcd r t)) := by ring
    _ = t * v := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right r t)]; ring

def typePurePhase {c t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (r : ℕ) (T : LocalType) : ℤ :=
  (typePureDelta s T - (r : ℤ) * T.2) % t

theorem typePurePhase_source_eq {c r t : ℕ} {d : GeneralLocalData (c ^ t)}
    (s : PureLocalData d) (n : ℕ) :
    typePurePhase s r (sourceType d (phasePeriod r t) n) =
      ((s.exponent n : ℤ) - (r : ℤ) * n) % t := by
  have hnat := ((Nat.mod_modEq n (phasePeriod r t)).mul_left' r).of_dvd (dvd_mul_phasePeriod r t)
  have hm : Int.ModEq (t : ℤ) ((r : ℤ) * (n % phasePeriod r t : ℕ)) ((r : ℤ) * n) := by
    apply Int.modEq_iff_dvd.mpr
    simpa only [Nat.cast_mul] using (Nat.modEq_iff_dvd.mp hnat)
  have he : Int.ModEq (t : ℤ) (typePureDelta s (sourceType d (phasePeriod r t) n))
      (s.exponent n : ℤ) := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(n.factorization.support.card : ℤ), ?_⟩
    rw [typePureDelta_source_eq]
    ring
  exact he.sub hm

#print axioms typeWeight_eq_power_mul_pureUnit
#print axioms typePureDelta_source_eq
#print axioms typePurePhase_source_eq

end LambertDigits.Binary
