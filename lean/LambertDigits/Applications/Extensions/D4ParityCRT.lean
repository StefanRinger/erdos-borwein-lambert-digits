import LambertDigits.Applications.Extensions.D4ParityLocal
import LambertDigits.Applications.Extensions.CarryPhaseApproximation

/-! The actual retained source parity is
evaluated over its original period, then factored by the finite CRT. -/
noncomputable section
open Finset LambertDigits.Binary LambertDigits.Partial
open scoped Classical BigOperators
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the exact difference
of the two phase indicators is the actual exponent and source sign. -/
theorem phaseIndicatorDifference (e n : ℕ) :
    (if ((e : ℤ) - (n : ℤ)) % 2 = 0 then (1 : ℝ) else 0) -
      (if ((e : ℤ) - (n : ℤ)) % 2 = 1 then (1 : ℝ) else 0) =
        (-1 : ℝ) ^ e * (-1 : ℝ) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two e, neg_one_pow_eq_pow_mod_two n]
  have he : e % 2 = 0 ∨ e % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases he with he | he <;> rcases hn with hn | hn
  · have hz : ((e : ℤ) - (n : ℤ)) % 2 = 0 := by omega
    norm_num [he, hn, hz]
  · have hz : ((e : ℤ) - (n : ℤ)) % 2 = 1 := by omega
    norm_num [he, hn, hz]
  · have hz : ((e : ℤ) - (n : ℤ)) % 2 = 1 := by omega
    norm_num [he, hn, hz]
  · have hz : ((e : ℤ) - (n : ℤ)) % 2 = 0 := by omega
    norm_num [he, hn, hz]

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), omission of
valuation zero and one from the actual type loses no exponent parity. -/
theorem d4CappedExponentSign (P k n : ℕ) :
    (-1 : ℝ) ^ d4TypeExponent (cappedSourceType d4Data 2 P k n) =
      ∏ p ∈ P.primesLE,
        d4LocalParitySign (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n) := by
  have hS : d4Data.S₀ = ∅ := rfl
  have hexp : d4TypeExponent (cappedSourceType d4Data 2 P k n) =
      ∑ p ∈ P.primesLE, d4LocalExponent
        (if 2 ≤ LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n
         then LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n else 0) := by
    unfold d4TypeExponent cappedSourceType cappedSourceValuations
    rw [Finsupp.sum_onFinset _ _ _ _ (by
      intro p hp
      exact d4LocalExponentZero)]
    apply sum_congr rfl
    intro p hp
    simp only [hp, ↓reduceIte, hS, Finset.notMem_empty, false_or]
  rw [hexp, ← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro p hp
  let v := LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n
  change (-1 : ℝ) ^ d4LocalExponent (if 2 ≤ v then v else 0) = d4LocalParitySign v
  by_cases hv : 2 ≤ v
  · simp only [hv, ↓reduceIte, d4LocalParitySign]
  · have hsmall : v = 0 ∨ v = 1 := by omega
    rcases hsmall with hzero | hone
    · simp [hv, hzero, d4LocalParitySign, d4LocalExponentZero]
    · simp [hv, hone, d4LocalParitySign,
        d4LocalExponentZero, d4LocalExponentOne]

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the prime-two
valuation already determines the original source parity, including zero. -/
theorem d4TwoSignAtCapped (k n : ℕ) (hk : 0 < k) :
    d4TwoParitySign (LambertDigits.Resonance.ZeroBlocks.cappedValuation 2 (k + 1) n) =
      (-1 : ℝ) ^ n *
        d4LocalParitySign (LambertDigits.Resonance.ZeroBlocks.cappedValuation 2 (k + 1) n) := by
  have hdiv : 0 < LambertDigits.Resonance.ZeroBlocks.cappedValuation 2 (k + 1) n ↔ 2 ∣ n := by
    simpa using ltCappedValuationIff Nat.prime_two (i := 0) hk n
  by_cases hv : LambertDigits.Resonance.ZeroBlocks.cappedValuation 2 (k + 1) n = 0
  · have hnot : ¬2 ∣ n := by intro h; have := hdiv.mpr h; omega
    have hn : n % 2 = 1 := by
      have hne : n % 2 ≠ 0 := by intro h; exact hnot (Nat.dvd_of_mod_eq_zero h)
      omega
    rw [neg_one_pow_eq_pow_mod_two n, hn]
    simp [d4TwoParitySign, hv, d4LocalParitySign, d4LocalExponentZero]
  · have hn : n % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (hdiv.mp (Nat.pos_of_ne_zero hv))
    rw [neg_one_pow_eq_pow_mod_two n, hn]
    simp [d4TwoParitySign, hv]

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the complete
retained phase test is exactly the product of its local valuation tests. -/
theorem d4CappedPhaseIndicatorProduct (P k n : ℕ) (hP : 2 ≤ P) (hk : 0 < k) :
    (if d4TypePhase (cappedSourceType d4Data 2 P k n) = 0 then (1 : ℝ) else 0) -
      (if d4TypePhase (cappedSourceType d4Data 2 P k n) = 1 then (1 : ℝ) else 0) =
      ∏ p ∈ P.primesLE,
        d4PrimeParitySign p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n) := by
  have htwo : 2 ∈ P.primesLE := Nat.mem_primesLE.mpr ⟨hP, Nat.prime_two⟩
  have hphase :
      (if d4TypePhase (cappedSourceType d4Data 2 P k n) = 0 then (1 : ℝ) else 0) -
        (if d4TypePhase (cappedSourceType d4Data 2 P k n) = 1 then (1 : ℝ) else 0) =
        (-1 : ℝ) ^ d4TypeExponent (cappedSourceType d4Data 2 P k n) * (-1 : ℝ) ^ n := by
    change (if ((d4TypeExponent (cappedSourceType d4Data 2 P k n) : ℤ) -
      (n % 2 : ℕ)) % 2 = 0 then (1 : ℝ) else 0) -
        (if ((d4TypeExponent (cappedSourceType d4Data 2 P k n) : ℤ) -
          (n % 2 : ℕ)) % 2 = 1 then (1 : ℝ) else 0) = _
    rw [phaseIndicatorDifference, ← neg_one_pow_eq_pow_mod_two n]
  rw [hphase, d4CappedExponentSign]
  have hprod := mul_prod_erase P.primesLE
    (fun p => d4LocalParitySign (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)) htwo
  have hprod' := mul_prod_erase P.primesLE
    (fun p => d4PrimeParitySign p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)) htwo
  have hodd : (∏ p ∈ P.primesLE.erase 2,
      d4PrimeParitySign p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)) =
      ∏ p ∈ P.primesLE.erase 2,
        d4LocalParitySign (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n) := by
    apply prod_congr rfl
    intro p hp
    simp [d4PrimeParitySign, (mem_erase.mp hp).1]
  rw [← hprod, ← hprod', hodd]
  simp only [d4PrimeParitySign, ↓reduceIte]
  rw [d4TwoSignAtCapped k n hk]
  ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), exact finite CRT
evaluation of the original capped source phase. The original type period
is retained until the proved periodic-mean adapter removes its extra two. -/
theorem d4CappedParityDifferenceCRT (P k : ℕ) (hP : 2 ≤ P) (hk : 0 < k) :
    d4CappedParityDifference P k =
      ∏ p ∈ P.primesLE,
        cappedGeometricMean (p : ℝ)⁻¹ (d4PrimeParitySign p) k := by
  let R := ∏ p ∈ P.primesLE, p ^ (k + 1)
  let f : ℕ → ℝ := fun n => ∏ p ∈ P.primesLE,
    d4PrimeParitySign p (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)
  have hR : 0 < R := prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primesLE hp).pos _)
  have hperiod (n : ℕ) : f (n + R) = f n := by
    apply prod_congr rfl
    intro p hp
    have hmod : Nat.ModEq R (n + R) n := by simp [Nat.ModEq]
    rw [LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_of_modEq
      (dvd_prod_of_mem (fun p => p ^ (k + 1)) hp) hmod]
  have hmean : d4CappedParityDifference P k =
      LambertDigits.Arithmetic.Model.residueAverage (typeModulus 2 P k) f := by
    unfold d4CappedParityDifference d4CappedParityMass
    rw [LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity_eq_average,
      LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity_eq_average]
    norm_num only
    change LambertDigits.Arithmetic.Model.residueAverage (typeModulus 2 P k)
      (fun n => if d4TypePhase (cappedSourceType d4Data 2 P k n) = 0
        then (1 : ℝ) else 0) -
      LambertDigits.Arithmetic.Model.residueAverage (typeModulus 2 P k)
      (fun n => if d4TypePhase (cappedSourceType d4Data 2 P k n) = 1
        then (1 : ℝ) else 0) = _
    unfold LambertDigits.Arithmetic.Model.residueAverage
    rw [← sub_div, ← sum_sub_distrib]
    apply congrArg (fun x : ℝ => x / (typeModulus 2 P k : ℝ))
    apply sum_congr rfl
    intro n hn
    exact d4CappedPhaseIndicatorProduct P k n hP hk
  rw [hmean]
  have hRQ : R ∣ typeModulus 2 P k := dvd_mul_left R 2
  have hperiodMean := LambertDigits.Arithmetic.Model.residueAverage_period_dvd hR
    (typeModulus_pos (by decide : 0 < 2) P k) hRQ f hperiod 0
  simpa only [Nat.add_zero] using hperiodMean.trans
    (cappedPrimeProductMean P.primesLE
      (fun p hp => Nat.prime_of_mem_primesLE hp) k d4PrimeParitySign)

/-- Paper: prop:carry-phase-d4 (Proposition D.2(a)), the original
finite parity difference has its two-adic factor and all odd-prime factors. -/
theorem d4CappedParityDifferenceFactorization (P k : ℕ)
    (hP : 2 ≤ P) (hk : 0 < k) :
    d4CappedParityDifference P k =
      cappedGeometricMean (1 / 2) d4TwoParitySign k *
        ∏ p ∈ P.primesLE.erase 2,
          cappedGeometricMean (p : ℝ)⁻¹ d4LocalParitySign k := by
  rw [d4CappedParityDifferenceCRT P k hP hk]
  have htwo : 2 ∈ P.primesLE := Nat.mem_primesLE.mpr ⟨hP, Nat.prime_two⟩
  rw [← mul_prod_erase P.primesLE
    (fun p => cappedGeometricMean (p : ℝ)⁻¹ (d4PrimeParitySign p) k) htwo]
  have htwoSign : d4PrimeParitySign 2 = d4TwoParitySign := by
    funext v
    simp [d4PrimeParitySign]
  have hodd : (∏ p ∈ P.primesLE.erase 2,
      cappedGeometricMean (p : ℝ)⁻¹ (d4PrimeParitySign p) k) =
      ∏ p ∈ P.primesLE.erase 2,
        cappedGeometricMean (p : ℝ)⁻¹ d4LocalParitySign k := by
    apply prod_congr rfl
    intro p hp
    have hsign : d4PrimeParitySign p = d4LocalParitySign := by
      funext v
      simp [d4PrimeParitySign, (mem_erase.mp hp).1]
    rw [hsign]
  rw [htwoSign, hodd]
  norm_num

end LambertDigits.Applications.Extensions
