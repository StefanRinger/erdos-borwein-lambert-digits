import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.CorrectionCoefficients

/-! # Finite divisor identity for the additive companion

Proposition: the exact divisor coefficients of the summable prime-power
Lambert correction are the difference between the completely additive
companion and the original additive function.
-/

open Finset

namespace LambertDigits.Averages

/-- Embed the finite prime-factor/exponent indices into the global correction indices. -/
def correctionPairEmbedding (n : ℕ) : (Σ _p : n.primeFactors, ℕ) ↪ Nat.Primes × ℕ where
  toFun v := (⟨v.1.val, Nat.prime_of_mem_primeFactors v.1.property⟩, v.2)
  inj' := by
    rintro ⟨p, k⟩ ⟨q, l⟩ h
    have hpq : p = q := Subtype.ext (congrArg (fun v => (v.1 : ℕ)) h)
    have hkl : k = l := congrArg Prod.snd h
    subst q
    subst l
    rfl

/-- The finite correction indices whose prime-power modulus divides `n`. -/
noncomputable def correctionIndices (n : ℕ) : Finset (Nat.Primes × ℕ) :=
  (n.primeFactors.attach.sigma (fun p => range (n.factorization p.val - 1))).map
    (correctionPairEmbedding n)

/-- Membership in the finite correction index set is exactly prime-power divisibility. -/
theorem mem_correctionIndices {n : ℕ} (hn : n ≠ 0) (v : Nat.Primes × ℕ) :
    v ∈ correctionIndices n ↔ correctionModulus v ∣ n := by
  classical
  constructor
  · intro hv
    obtain ⟨⟨p, k⟩, hp, h⟩ := mem_map.mp hv
    subst v
    have hk := mem_range.mp (mem_sigma.mp hp).2
    change k < n.factorization p.val - 1 at hk
    apply (Nat.prime_of_mem_primeFactors p.property).pow_dvd_iff_le_factorization hn |>.mpr
    change k + 2 ≤ n.factorization p.val
    omega
  · intro hv
    have hk := v.1.prop.pow_dvd_iff_le_factorization hn |>.mp hv
    have hp : (v.1 : ℕ) ∈ n.primeFactors :=
      v.1.prop.mem_primeFactors ((dvd_pow_self _ (by omega : v.2 + 2 ≠ 0)).trans hv) hn
    apply mem_map.mpr
    refine ⟨⟨⟨v.1.val, hp⟩, v.2⟩, ?_, ?_⟩
    · apply mem_sigma.mpr
      refine ⟨mem_attach _ _, mem_range.mpr ?_⟩
      change v.2 < n.factorization v.1.val - 1
      omega
    · rfl

open Classical in
/-- The correction moduli are exactly the divisors lying in the global prime-power image. -/
theorem image_correctionIndices {n : ℕ} (hn : n ≠ 0) :
    (correctionIndices n).image correctionModulus =
      n.divisors.filter (fun q => q ∈ Set.range correctionModulus) := by
  ext q
  simp only [mem_image, mem_filter, Nat.mem_divisors, Set.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨(mem_correctionIndices hn v).mp hv, hn⟩, v, rfl⟩
  · rintro ⟨⟨hq, _⟩, v, rfl⟩
    exact ⟨v, (mem_correctionIndices hn v).mpr hq, rfl⟩

/-- Shifting a range by two gives the exponents used in Proposition.
-/
theorem sum_range_sub_one_eq_Icc_two {A : Type*} [AddCommMonoid A]
    (g : ℕ → A) (m : ℕ) :
    ∑ k ∈ range (m - 1), g (k + 2) = ∑ k ∈ Icc 2 m, g k := by
  apply sum_bij (fun k _ => k + 2)
  · intro k hk
    simp only [mem_range] at hk
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k _ l _ h
    omega
  · intro k hk
    obtain ⟨hk2, hkm⟩ := mem_Icc.mp hk
    exact ⟨k - 2, mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

/-- Summing over correction indices recovers the prime-power double sum. -/
theorem sum_correctionIndices (f : ℕ → ℤ) (n : ℕ) :
    ∑ v ∈ correctionIndices n, primePowerCorrection f v.1 (v.2 + 2) =
      ∑ p ∈ n.primeFactors, ∑ k ∈ Icc 2 (n.factorization p),
        primePowerCorrection f p k := by
  classical
  rw [correctionIndices, sum_map, sum_sigma]
  change (∑ p ∈ n.primeFactors.attach, ∑ k ∈ range (n.factorization p.val - 1),
    primePowerCorrection f p.val (k + 2)) = _
  simp only [sum_range_sub_one_eq_Icc_two]
  exact sum_attach _ (fun p => ∑ k ∈ Icc 2 (n.factorization p),
    primePowerCorrection f p k)

/-- The finite divisor coefficients of the Lambert correction are exactly `f* - f`.
This is the coefficient identity in Proposition, before any infinite-series exchange.
-/
theorem lambertDivisorSum_correctionCoefficients {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {n : ℕ} (hn : n ≠ 0) :
    lambertDivisorSum (correctionCoefficients f) n = additiveCompanion f n - f n := by
  classical
  have hcut (q : ℕ) : (if 2 ≤ q then correctionCoefficients f q else 0) =
      correctionCoefficients f q := by
    split_ifs with hq
    · rfl
    · exact (correctionCoefficients_eq_zero_of_lt_four f (by omega)).symm
  rw [lambertDivisorSum, sum_congr rfl (fun q _ => hcut q)]
  calc ∑ q ∈ n.divisors, correctionCoefficients f q =
      ∑ q ∈ n.divisors.filter (fun q => q ∈ Set.range correctionModulus),
        correctionCoefficients f q := by
          symm
          rw [sum_filter]
          exact sum_congr rfl fun q _ => by
            split_ifs with hq
            · rfl
            · exact (correctionCoefficients_eq_zero f hq).symm
    _ = ∑ v ∈ correctionIndices n, correctionCoefficients f (correctionModulus v) := by
          rw [← image_correctionIndices hn, sum_image]
          exact fun _ _ _ _ h => correctionModulus_injective h
    _ = ∑ v ∈ correctionIndices n, primePowerCorrection f v.1 (v.2 + 2) :=
          sum_congr rfl fun v _ => correctionCoefficients_modulus f v
    _ = additiveCompanion f n - f n := by
          rw [sum_correctionIndices, additiveCompanion_sub_eq_sum_corrections hf hn]

end LambertDigits.Averages
