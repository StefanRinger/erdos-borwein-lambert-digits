import LambertDigits.Rates.RankinLocal
import LambertDigits.Rates.FactorWeight

/-!
# Rankin means on growing complete CRT periods

Every quantity is a finite residue average. The limiting geometric
products are proved from those averages, including the conditional
moments for each actual divisor in the octave interval.
-/

noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Averages.Ordinary
open scoped Topology Classical

namespace LambertDigits.Rates

/-- The complete finite-prime mean-value product. -/
def rankinEulerProduct (u : ℝ) (D : ℕ) : ℝ :=
  ∏ p ∈ D.primesLE, rankinLocalFactor u p

theorem rankinEulerProduct_pos {u : ℝ} (hu : u < 2) (D : ℕ) :
    0 < rankinEulerProduct u D :=
  prod_pos fun p hp => rankinLocalFactor_pos hu (Nat.prime_of_mem_primesLE hp)

/-- A growing prime-power period for a fixed finite prime family. -/
def rankinModulus (D K : ℕ) : ℕ := ∏ p : TablePrime D, p.val ^ K

instance rankinPrimePower_neZero (D K : ℕ) (p : TablePrime D) : NeZero (p.val ^ K) :=
  ⟨pow_ne_zero K p.prime.ne_zero⟩

theorem rankinModulus_pos (D K : ℕ) : 0 < rankinModulus D K :=
  prod_pos fun p _ => pow_pos p.prime.pos K

instance rankinModulus_neZero (D K : ℕ) : NeZero (rankinModulus D K) :=
  ⟨(rankinModulus_pos D K).ne'⟩

theorem rankinModuli_pairwise (D K : ℕ) :
    Pairwise (fun p q : TablePrime D => Nat.Coprime (p.val ^ K) (q.val ^ K)) := by
  intro p q hpq
  exact ((Nat.coprime_primes p.prime q.prime).mpr
    (fun h => hpq (Subtype.ext h))).pow K K

def rankinCRT (D K : ℕ) : ZMod (rankinModulus D K) ≃+*
    (∀ p : TablePrime D, ZMod (p.val ^ K)) :=
  ZMod.prodEquivPi (fun p : TablePrime D => p.val ^ K) (rankinModuli_pairwise D K)

theorem rankinCRT_val (D K : ℕ) (n : ZMod (rankinModulus D K)) (p : TablePrime D) :
    (rankinCRT D K n p).val = n.val % p.val ^ K := by
  have h := congrFun (map_natCast (rankinCRT D K) n.val) p
  have hcast : rankinCRT D K n p = (n.val : ZMod (p.val ^ K)) := by
    simpa only [ZMod.natCast_zmod_val, Pi.natCast_apply] using h
  rw [hcast, ZMod.val_natCast]

def rankinMultiplicity (D K n : ℕ) : ℕ :=
  ∑ p : TablePrime D, truncatedValuation p.val K n

theorem rankinMultiplicity_pow (D K : ℕ) (u : ℝ) (n : ZMod (rankinModulus D K)) :
    u ^ rankinMultiplicity D K n.val =
      ∏ p : TablePrime D, u ^ truncatedValuation p.val K (rankinCRT D K n p).val := by
  rw [rankinMultiplicity, ← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro p hp
  rw [rankinCRT_val, truncatedValuation_mod]

theorem dvd_rankinModulus {D K d : ℕ} (hK : D ≤ K) (hd0 : d ≠ 0) (hdD : d ≤ D) :
    d ∣ rankinModulus D K := by
  rw [← table_factorization_product hd0 hdD, rankinModulus]
  apply prod_dvd_prod_of_dvd
  intro p hp
  exact Nat.pow_dvd_pow p.val (((Nat.factorization_lt p.val hd0).le.trans hdD).trans hK)

theorem lcmUpto_dvd_rankinModulus {D K : ℕ} (hK : D ≤ K) :
    Nat.lcmUpto D ∣ rankinModulus D K := by
  rw [Nat.lcmUpto]
  apply Finset.lcm_dvd
  intro d hd
  exact dvd_rankinModulus hK (Nat.ne_of_gt (mem_Icc.mp hd).1) (mem_Icc.mp hd).2

theorem rankin_local_divisibility_iff {D K d : ℕ} (hK : D ≤ K)
    (hd0 : d ≠ 0) (hdD : d ≤ D) (n : ZMod (rankinModulus D K)) :
    (∀ p : TablePrime D, p.val ^ d.factorization p.val ∣ (rankinCRT D K n p).val) ↔
      d ∣ n.val := by
  rw [table_divisibility_iff hd0 hdD]
  apply forall_congr'
  intro p
  rw [rankinCRT_val]
  exact Nat.dvd_mod_iff (Nat.pow_dvd_pow p.val
    (((Nat.factorization_lt p.val hd0).le.trans hdD).trans hK))

theorem rankin_conditional_observable {D K d : ℕ} (hK : D ≤ K)
    (hd0 : d ≠ 0) (hdD : d ≤ D) (u : ℝ) (n : ZMod (rankinModulus D K)) :
    (if d ∣ n.val then u ^ rankinMultiplicity D K n.val else 0) =
      ∏ p : TablePrime D,
        if p.val ^ d.factorization p.val ∣ (rankinCRT D K n p).val then
          u ^ truncatedValuation p.val K (rankinCRT D K n p).val else 0 := by
  rw [Fintype.prod_ite_zero]
  simp only [rankin_local_divisibility_iff hK hd0 hdD n]
  rw [rankinMultiplicity_pow]

/-- A conditional multiplicity moment over the full CRT period. -/
def rankinConditionalMean (D K d : ℕ) (u : ℝ) : ℝ :=
  uniformMean (fun n : ZMod (rankinModulus D K) =>
    if d ∣ n.val then u ^ rankinMultiplicity D K n.val else 0)

/-- Exact independence gives the complete product of local conditional means. -/
theorem rankinConditionalMean_eq_prod {D K d : ℕ} (hK : D ≤ K)
    (hd0 : d ≠ 0) (hdD : d ≤ D) (u : ℝ) :
    rankinConditionalMean D K d u =
      ∏ p : TablePrime D, localRankinMean p.val K (d.factorization p.val) u := by
  haveI : NeZero (∏ p : TablePrime D, p.val ^ K) := rankinModulus_neZero D K
  unfold rankinConditionalMean
  simp_rw [rankin_conditional_observable hK hd0 hdD u]
  change uniformMean (fun n : ZMod (∏ p : TablePrime D, p.val ^ K) =>
    ∏ p : TablePrime D,
      if p.val ^ d.factorization p.val ∣
          (ZMod.prodEquivPi (fun p : TablePrime D => p.val ^ K) (rankinModuli_pairwise D K) n p).val
      then u ^ truncatedValuation p.val K
          (ZMod.prodEquivPi (fun p : TablePrime D => p.val ^ K) (rankinModuli_pairwise D K) n p).val
      else 0) = _
  rw [uniformMean_crt_prod (fun p : TablePrime D => p.val ^ K)
    (rankinModuli_pairwise D K)
    (fun (p : TablePrime D) (x : ZMod (p.val ^ K)) =>
      if p.val ^ d.factorization p.val ∣ x.val then
        u ^ truncatedValuation p.val K x.val else 0)]
  rfl

/-- Conditional means converge to the literal complete geometric product. -/
theorem rankinConditionalMean_tendsto {D d : ℕ} (hd0 : d ≠ 0) (hdD : d ≤ D)
    {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u < 2) :
    Tendsto (fun K : ℕ => rankinConditionalMean D K d u) atTop
      (𝓝 ((factorWeight u d / d) * rankinEulerProduct u D)) := by
  have hlim : Tendsto
      (fun K : ℕ => ∏ p : TablePrime D, localRankinMean p.val K (d.factorization p.val) u)
      atTop (𝓝 (∏ p : TablePrime D,
        (u / p.val) ^ d.factorization p.val * rankinLocalFactor u p.val)) := by
    apply tendsto_finsetProd
    intro p hp
    exact localRankinMean_tendsto p.prime (d.factorization p.val) hu0 hu2
  have hid : (∏ p : TablePrime D,
      (u / p.val) ^ d.factorization p.val * rankinLocalFactor u p.val) =
        (factorWeight u d / d) * rankinEulerProduct u D := by
    simp_rw [div_pow]
    rw [prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum,
      table_factorization_sum hd0 hdD]
    have hden : (∏ p : TablePrime D, (p.val : ℝ) ^ d.factorization p.val) = (d : ℝ) := by
      exact_mod_cast table_factorization_product hd0 hdD
    rw [hden, prod_coe_sort D.primesLE (fun p : ℕ => rankinLocalFactor u p)]
    rfl
  rw [hid] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop D] with K hK
  exact (rankinConditionalMean_eq_prod hK hd0 hdD u).symm

/-- In every sufficiently large period the octave event has its original exact density. -/
theorem rankinMean_octaveHit {D K : ℕ} (hK : D ≤ K) :
    uniformMean (fun n : ZMod (rankinModulus D K) =>
      if octaveHit D n.val then (1 : ℝ) else 0) = octaveDensity D := by
  rw [uniformMean_zmod_eq_range (Q := rankinModulus D K)
    (fun n : ℕ => if octaveHit D n then (1 : ℝ) else 0)]
  exact octaveDensity_eq_mean_of_period_dvd (rankinModulus_pos D K)
    (lcmUpto_dvd_rankinModulus hK)

end LambertDigits.Rates
