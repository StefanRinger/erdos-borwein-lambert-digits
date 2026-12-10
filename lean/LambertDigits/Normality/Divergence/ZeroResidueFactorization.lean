import LambertDigits.Normality.Divergence.ZeroResidueCoefficients

/-! # Actual residue data for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
def activeCorePrimes {a : ℕ} (d : MStarDataDiv a) (w z m : ℕ) : Finset ℕ :=
  m.factorization.support.filter (fun p => p ∈ d.P₀ ∧ w < p ∧ p ≤ z)

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
def activeCore {a : ℕ} (d : MStarDataDiv a) (w z m : ℕ) : ℕ :=
  ∏ p ∈ d.activeCorePrimes w z m, p

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
def activeCoreCount {a : ℕ} (d : MStarDataDiv a) (w z m : ℕ) : ℕ :=
  (d.activeCorePrimes w z m).card

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
def upperActivePrimes {a : ℕ} (d : MStarDataDiv a) (z m : ℕ) : Finset ℕ :=
  m.factorization.support.filter (fun p => p ∈ d.P₀ ∧ z < p)

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
def upperActiveCount {a : ℕ} (d : MStarDataDiv a) (z m : ℕ) : ℕ :=
  (d.upperActivePrimes z m).card

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem prime_of_mem_activeCorePrimes {a : ℕ} (d : MStarDataDiv a) {w z m p : ℕ}
    (hp : p ∈ d.activeCorePrimes w z m) : p.Prime :=
  d.P₀_prime p (mem_filter.mp hp).2.1

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem activeCorePrimes_eq_window_filter {a : ℕ} (d : MStarDataDiv a)
    {w z m : ℕ} (hm : 0 < m) :
    d.activeCorePrimes w z m =
      (z.primesLE.filter (fun p => p ∈ d.P₀ ∧ w < p)).filter (fun p => p ∣ m) := by
  ext p
  simp only [activeCorePrimes, mem_filter, Nat.mem_primesLE, Nat.support_factorization,
    Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hdiv⟩, hP, hpw, hpz⟩
    exact ⟨⟨⟨hpz, hp⟩, hP, hpw⟩, hdiv.1⟩
  · rintro ⟨⟨⟨hpz, hp⟩, hP, hpw⟩, hdiv⟩
    exact ⟨⟨hp, hdiv, Nat.ne_of_gt hm⟩, hP, hpw, hpz⟩

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem activeCore_primeFactors {a : ℕ} (d : MStarDataDiv a) (w z m : ℕ) :
    (d.activeCore w z m).primeFactors = d.activeCorePrimes w z m := by
  apply Nat.primeFactors_prod
  exact fun p hp => d.prime_of_mem_activeCorePrimes hp

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem activeCore_pos {a : ℕ} (d : MStarDataDiv a) (w z m : ℕ) :
    0 < d.activeCore w z m := by
  apply prod_pos
  exact fun p hp => (d.prime_of_mem_activeCorePrimes hp).pos

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem activeCore_squarefree {a : ℕ} (d : MStarDataDiv a) (w z m : ℕ) :
    Squarefree (d.activeCore w z m) := by
  unfold activeCore
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (d.prime_of_mem_activeCorePrimes hp).squarefree)
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (d.prime_of_mem_activeCorePrimes hp)
    (d.prime_of_mem_activeCorePrimes hq)).mpr hpq

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem activeCore_dvd {a : ℕ} (d : MStarDataDiv a) (w z m : ℕ) :
    d.activeCore w z m ∣ m := by
  have hsub : d.activeCorePrimes w z m ⊆ m.primeFactors := by
    intro p hp
    simpa only [Nat.support_factorization] using (mem_filter.mp hp).1
  exact (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans m.prod_primeFactors_dvd

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem activeCore_coprime_supportModulus {a : ℕ} (d : MStarDataDiv a) (w z m : ℕ) :
    Nat.Coprime (d.activeCore w z m) (supportModulus w) := by
  apply Nat.Coprime.prod_left
  intro p hp
  exact prime_coprime_supportModulus (d.prime_of_mem_activeCorePrimes hp)
    (mem_filter.mp hp).2.2.1

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem activeCore_coprime_of_shifts {a : ℕ} (d : MStarDataDiv a)
    {w z n j k : ℕ} (hj : j ≤ w) (hk : k ≤ w) (hjk : j ≠ k) :
    Nat.Coprime (d.activeCore w z (n + j)) (d.activeCore w z (n + k)) := by
  apply Nat.coprime_of_dvd
  intro p hp hpj hpk
  have hpCore : p ∈ d.activeCorePrimes w z (n + j) := by
    rw [← d.activeCore_primeFactors]
    exact hp.mem_primeFactors hpj (d.activeCore_pos w z (n + j)).ne'
  have hpw : w < p := (mem_filter.mp hpCore).2.2.1
  have hdivj : p ∣ n + j := hpj.trans (d.activeCore_dvd w z (n + j))
  have hdivk : p ∣ n + k := hpk.trans (d.activeCore_dvd w z (n + k))
  have hmod : Nat.ModEq p (n + j) (n + k) := by
    show (n + j) % p = (n + k) % p
    rw [Nat.mod_eq_zero_of_dvd hdivj, Nat.mod_eq_zero_of_dvd hdivk]
  have hshift : Nat.ModEq p j k := Nat.ModEq.add_left_cancel' n hmod
  exact hjk (hshift.eq_of_lt_of_lt (hj.trans_lt hpw) (hk.trans_lt hpw))

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem activeCoreCount_eq_omega {a : ℕ} (d : MStarDataDiv a) (w z m : ℕ) :
    d.activeCoreCount w z m = LambertDigits.Arithmetic.Model.omega (d.activeCore w z m) := by
  have hω (n : ℕ) : LambertDigits.Arithmetic.Model.omega n = n.primeFactors.card := by
    simp only [LambertDigits.Arithmetic.Model.omega, ArithmeticFunction.cardDistinctFactors_apply,
      Nat.primeFactors, List.card_toFinset]
  rw [hω, d.activeCore_primeFactors]
  rfl

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem simpleActive_of_large {a : ℕ} (d : MStarDataDiv a)
    {w m p : ℕ} (hm : 0 < m) (hreg : regularSite w m)
    (hsupp : p ∈ m.factorization.support) (hP : p ∈ d.P₀) (hpw : w < p) :
    p ∈ d.simpleActivePrimes m := by
  have hvpos : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
  have hvle := regularSite_large_valuation_le_one hm hreg (d.P₀_prime p hP) hpw
  exact d.mem_simpleActivePrimes.mpr ⟨hsupp, hP, by omega⟩

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem activeExponent_eq_gamma_core_upper {a : ℕ} (d : MStarDataDiv a)
    {w z m : ℕ} (hm : 0 < m) (hwz : w ≤ z) (hreg : regularSite w m) :
    d.activeExponent m =
      d.residueGamma w m + d.activeCoreCount w z m + d.upperActiveCount z m := by
  let T := (d.simpleActivePrimes m).filter (fun p => ¬p ≤ w)
  have hcore : T.filter (fun p => p ≤ z) = d.activeCorePrimes w z m := by
    ext p
    simp only [T, activeCorePrimes, mem_filter]
    constructor
    · rintro ⟨⟨hsimple, hpw⟩, hpz⟩
      obtain ⟨hsupp, hP, hv⟩ := d.mem_simpleActivePrimes.mp hsimple
      exact ⟨hsupp, hP, by omega, hpz⟩
    · rintro ⟨hsupp, hP, hpw, hpz⟩
      exact ⟨⟨simpleActive_of_large d hm hreg hsupp hP hpw, by omega⟩, hpz⟩
  have hupper : T.filter (fun p => ¬p ≤ z) = d.upperActivePrimes z m := by
    ext p
    simp only [T, upperActivePrimes, mem_filter]
    constructor
    · rintro ⟨⟨hsimple, hpw⟩, hpz⟩
      obtain ⟨hsupp, hP, hv⟩ := d.mem_simpleActivePrimes.mp hsimple
      exact ⟨hsupp, hP, by omega⟩
    · rintro ⟨hsupp, hP, hpz⟩
      have hpw : w < p := lt_of_le_of_lt hwz hpz
      exact ⟨⟨simpleActive_of_large d hm hreg hsupp hP hpw, by omega⟩, by omega⟩
  have hsplit₁ := card_filter_add_card_filter_not (s := d.simpleActivePrimes m) (fun p => p ≤ w)
  have hsplit₂ := card_filter_add_card_filter_not (s := T) (fun p => p ≤ z)
  calc
    _ = ((d.simpleActivePrimes m).filter (fun p => p ≤ w)).card + T.card := hsplit₁.symm
    _ = d.residueGamma w m +
        ((d.activeCorePrimes w z m).card + (d.upperActivePrimes z m).card) := by
      rw [← hsplit₂, hcore, hupper, ← d.residueGamma_eq_smallActive hm hreg]
    _ = _ := by unfold activeCoreCount upperActiveCount; omega

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem coeff_eq_residueUnit_mul_pow {a : ℕ} (d : MStarDataDiv a)
    {w z m : ℕ} (hm : 0 < m) (hwz : w ≤ z)
    (hS : ∀ p ∈ d.S₀, p ≤ w) (hreg : regularSite w m) :
    d.coeff m = d.residueUnit w m * (a : ℤ) ^
      (d.residueGamma w m + d.activeCoreCount w z m + d.upperActiveCount z m) := by
  rw [d.coeff_eq_unit_mul_pow, d.residueUnit_eq_coefficientUnit hm hS hreg,
    d.activeExponent_eq_gamma_core_upper hm hwz hreg]

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem coeff_eq_residueUnit_mul_pow_of_modEq {a : ℕ} (d : MStarDataDiv a)
    {w z m b : ℕ} (hm : 0 < m) (hwz : w ≤ z)
    (hS : ∀ p ∈ d.S₀, p ≤ w) (hreg : regularSite w m)
    (hmod : Nat.ModEq (supportModulus w) m b) :
    d.coeff m = d.residueUnit w b * (a : ℤ) ^
      (d.residueGamma w b + d.activeCoreCount w z m + d.upperActiveCount z m) := by
  rw [d.coeff_eq_residueUnit_mul_pow hm hwz hS hreg,
    d.residueUnit_eq_of_modEq hS hmod, d.residueGamma_eq_of_modEq hmod]

/-- Paper: zero:height. Copied local residue argument for the divergence data.
-/
theorem coeff_resonant_real_regular {c r : ℕ} (d : MStarDataDiv (c ^ r))
    {w z m b : ℕ} (hm : 0 < m) (hwz : w ≤ z)
    (hS : ∀ p ∈ d.S₀, p ≤ w) (hreg : regularSite w m)
    (hmod : Nat.ModEq (supportModulus w) m b) :
    (d.coeff m : ℝ) = (d.residueUnit w b : ℝ) * (c : ℝ) ^
      (r * (d.residueGamma w b + d.activeCoreCount w z m + d.upperActiveCount z m)) := by
  rw [d.coeff_eq_residueUnit_mul_pow_of_modEq hm hwz hS hreg hmod]
  push_cast
  rw [pow_mul]

#check @activeCorePrimes
#print axioms activeCorePrimes
#check @activeCore
#print axioms activeCore
#check @activeCoreCount
#print axioms activeCoreCount
#check @upperActivePrimes
#print axioms upperActivePrimes
#check @upperActiveCount
#print axioms upperActiveCount
#check @prime_of_mem_activeCorePrimes
#print axioms prime_of_mem_activeCorePrimes
#check @activeCorePrimes_eq_window_filter
#print axioms activeCorePrimes_eq_window_filter
#check @activeCore_primeFactors
#print axioms activeCore_primeFactors
#check @activeCore_pos
#print axioms activeCore_pos
#check @activeCore_squarefree
#print axioms activeCore_squarefree
#check @activeCore_dvd
#print axioms activeCore_dvd
#check @activeCore_coprime_supportModulus
#print axioms activeCore_coprime_supportModulus
#check @activeCore_coprime_of_shifts
#print axioms activeCore_coprime_of_shifts
#check @activeCoreCount_eq_omega
#print axioms activeCoreCount_eq_omega
#check @simpleActive_of_large
#print axioms simpleActive_of_large
#check @activeExponent_eq_gamma_core_upper
#print axioms activeExponent_eq_gamma_core_upper
#check @coeff_eq_residueUnit_mul_pow
#print axioms coeff_eq_residueUnit_mul_pow
#check @coeff_eq_residueUnit_mul_pow_of_modEq
#print axioms coeff_eq_residueUnit_mul_pow_of_modEq
#check @coeff_resonant_real_regular
#print axioms coeff_resonant_real_regular

end MStarDataDiv
end LambertDigits.Normality.Divergence
