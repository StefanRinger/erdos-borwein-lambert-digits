import LambertDigits.Thin.DisksValuations
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.PrimeCounting

/-!
# A concrete slice modulus

After choosing Y and H ≥ 3Y, we use exponent H + 1 at each prime ℓ ≤ H
with ℓ ≠ p. It satisfies ℓ^(H+1) > H ≥ 3Y, so it only replaces the
paper's minimal exponents by larger ones. The p-valuation is still
exactly v−1. T is chosen later.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- The small primes with the distinguished prime removed. -/
def slicePrimeSet (p H : ℕ) : Finset ℕ := (Nat.primesBelow (H + 1)).erase p

/-- A concrete admissible choice of the modulus M from Lemma.
-/
def sliceModulus (p v H : ℕ) : ℕ :=
  p ^ (v - 1) * ∏ ℓ ∈ slicePrimeSet p H, ℓ ^ (H + 1)

@[simp] theorem mem_slicePrimeSet {p H ℓ : ℕ} :
    ℓ ∈ slicePrimeSet p H ↔ ℓ.Prime ∧ ℓ ≤ H ∧ ℓ ≠ p := by
  simp only [slicePrimeSet, mem_erase, Nat.mem_primesBelow, Nat.lt_succ_iff]
  tauto

private theorem slicePrimeProduct_pos (p H : ℕ) :
    0 < ∏ ℓ ∈ slicePrimeSet p H, ℓ ^ (H + 1) := by
  apply prod_pos
  intro ℓ hℓ
  exact pow_pos (mem_slicePrimeSet.mp hℓ).1.pos _

theorem sliceModulus_pos {p : ℕ} (hp : p.Prime) (v H : ℕ) :
    0 < sliceModulus p v H :=
  mul_pos (pow_pos hp.pos _) (slicePrimeProduct_pos p H)

private theorem slicePrimeProduct_not_dvd {p : ℕ} (hp : p.Prime) (H : ℕ) :
    ¬ p ∣ ∏ ℓ ∈ slicePrimeSet p H, ℓ ^ (H + 1) := by
  apply hp.prime.not_dvd_finsetProd
  intro ℓ hℓ hdiv
  obtain ⟨hℓp, _, hℓne⟩ := mem_slicePrimeSet.mp hℓ
  have heq : p = ℓ := (Nat.prime_dvd_prime_iff_eq hp hℓp).mp (hp.dvd_of_dvd_pow hdiv)
  exact hℓne heq.symm

/-- The p-valuation of the modulus is exactly v−1. -/
theorem sliceModulus_factorization {p : ℕ} (hp : p.Prime) (v H : ℕ) :
    (sliceModulus p v H).factorization p = v - 1 := by
  unfold sliceModulus
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (slicePrimeProduct_pos p H).ne',
    Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (slicePrimeProduct_not_dvd hp H), add_zero]

/-- The gcd for the exact residue-class probability of the p-event. -/
theorem sliceModulus_gcd {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) (H : ℕ) :
    Nat.gcd (p ^ v) (sliceModulus p v H) = p ^ (v - 1) := by
  have hpow : p ^ v = p ^ (v - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hv]
  have hcop : Nat.Coprime p (∏ ℓ ∈ slicePrimeSet p H, ℓ ^ (H + 1)) :=
    (hp.coprime_iff_not_dvd).mpr (slicePrimeProduct_not_dvd hp H)
  rw [hpow, sliceModulus, Nat.gcd_mul_left, hcop.gcd_eq_one, Nat.mul_one]

theorem sliceModulus_p_power_dvd (p v H : ℕ) : p ^ (v - 1) ∣ sliceModulus p v H :=
  dvd_mul_right _ _

/-- Every other small prime occurs with more than sufficient exponent. -/
theorem sliceModulus_other_power_dvd {p H ℓ : ℕ} (v : ℕ)
    (hℓ : ℓ.Prime) (hℓH : ℓ ≤ H) (hℓp : ℓ ≠ p) :
    ℓ ^ (H + 1) ∣ sliceModulus p v H := by
  apply dvd_mul_of_dvd_right
  exact dvd_prod_of_mem (fun r : ℕ => r ^ (H + 1))
    (mem_slicePrimeSet.mpr ⟨hℓ, hℓH, hℓp⟩)

/-- The chosen modulus exceeds H, and in particular exceeds 3Y. -/
theorem sliceModulus_gt_cutoff {p : ℕ} (hp : p.Prime) (v : ℕ)
    {H : ℕ} (hH : 3 ≤ H) : H < sliceModulus p v H := by
  have hex : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ H ∧ ℓ ≠ p := by
    by_cases hp2 : p = 2
    · refine ⟨3, by decide, hH, ?_⟩
      omega
    · exact ⟨2, Nat.prime_two, by omega, Ne.symm hp2⟩
  obtain ⟨ℓ, hℓ, hℓH, hℓp⟩ := hex
  have hpow : H + 1 < ℓ ^ (H + 1) := Nat.lt_pow_self hℓ.one_lt
  have hle : ℓ ^ (H + 1) ≤ sliceModulus p v H :=
    Nat.le_of_dvd (sliceModulus_pos hp v H) (sliceModulus_other_power_dvd v hℓ hℓH hℓp)
  omega

/-- The required real version M > 3Y. -/
theorem sliceModulus_gt_three_mul {p : ℕ} (hp : p.Prime) (v : ℕ)
    {H : ℕ} {Y : ℝ} (hY : 1 ≤ Y) (hH : 3 * Y ≤ H) :
    3 * Y < (sliceModulus p v H : ℝ) := by
  have hH3 : 3 ≤ H := by exact_mod_cast (show (3 : ℝ) ≤ H by linarith)
  exact hH.trans_lt (by exact_mod_cast sliceModulus_gt_cutoff hp v hH3)

/-- Other small primes retain their valuations at every position n ≤ H. -/
theorem sliceModulus_other_factorization {p H ℓ n : ℕ} (v t : ℕ)
    (hℓ : ℓ.Prime) (hℓH : ℓ ≤ H) (hℓp : ℓ ≠ p)
    (hn : 0 < n) (hnH : n ≤ H) :
    (n + t * sliceModulus p v H).factorization ℓ = n.factorization ℓ := by
  apply factorization_add_eq_of_not_dvd_pow hℓ hn
  · exact dvd_mul_of_dvd_right (sliceModulus_other_power_dvd v hℓ hℓH hℓp) t
  · intro hd
    have hle : ℓ ^ (H + 1) ≤ n := Nat.le_of_dvd hn hd
    have hpow : H + 1 < ℓ ^ (H + 1) := Nat.lt_pow_self hℓ.one_lt
    omega

/-- Multiplying the modulus by a positive sample number not divisible
by p preserves the p-valuation v−1. -/
theorem sliceModulus_multiple_factorization {p t : ℕ} (hp : p.Prime)
    (ht : 0 < t) (hpt : ¬ p ∣ t) (v H : ℕ) :
    (t * sliceModulus p v H).factorization p = v - 1 := by
  rw [Nat.factorization_mul ht.ne' (sliceModulus_pos hp v H).ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpt, sliceModulus_factorization hp, zero_add]

/-- Exactly one power of p is removed at the distinguished index. -/
theorem sliceModulus_center_factorization {p v m t : ℕ} (hp : p.Prime)
    (hv : 1 ≤ v) (hm : 0 < m) (ht : 0 < t) (hpt : ¬ p ∣ t)
    (hmv : m.factorization p = v) (H : ℕ) :
    (m + t * sliceModulus p v H).factorization p = v - 1 := by
  apply factorization_slice_center hp hv hm
    (mul_pos ht (sliceModulus_pos hp v H)) hmv
  exact sliceModulus_multiple_factorization hp ht hpt v H

/-- Away from the center, the p-valuation is unchanged provided the
explicit p-event, divisibility by p^v, does not occur. -/
theorem sliceModulus_offcenter_factorization {p v m i₀ I i : ℕ}
    (hp : p.Prime) (hv : 1 ≤ v) (hm : 0 < m)
    (hmv : m.factorization p = v) (hi₀m : i₀ ≤ m)
    (hi₀I : i₀ ≤ I) (hi : 1 ≤ i) (hiI : i ≤ I) (hii₀ : i ≠ i₀)
    (hIp : I < p ^ v) (H t : ℕ)
    (hgood : ¬ p ^ v ∣ m - i₀ + i + t * sliceModulus p v H) :
    (m - i₀ + i + t * sliceModulus p v H).factorization p =
      (m - i₀ + i).factorization p := by
  have hmv' : p ^ v ∣ m := (hp.pow_dvd_iff_le_factorization hm.ne').mpr hmv.ge
  have hnot : ¬ p ^ v ∣ m - i₀ + i :=
    not_dvd_offcenter_window hmv' hi₀m hi₀I hiI hii₀ hIp
  have hs : v - 1 + 1 = v := Nat.sub_add_cancel hv
  apply factorization_add_eq_below_next_power hp (by omega)
    (dvd_mul_of_dvd_right (sliceModulus_p_power_dvd p v H) t)
  · simpa only [hs] using hnot
  · simpa only [hs] using hgood

end LambertDigits.Thin
