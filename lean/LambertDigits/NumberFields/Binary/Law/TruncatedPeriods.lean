import LambertDigits.NumberFields.Binary.Law.TruncatedData
import LambertDigits.NumberFields.Binary.Law.LowFrequencyFiniteHeights

/-!
# Finite periodicity of the actual truncated marks

After truncation, the factor E−t·ω_(P₀) and the unit U are determined
by a fixed prime-power modulus. A positive representative is chosen
for the technical value n=0; this avoids the false assertion that
Lean's factorization of zero is periodic.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Binary.FiniteEncoding
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem cutValuation_eq_zero_iff (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (p v : ℕ) : d.cutValuation sites k p v = 0 ↔ v = 0 := by
  unfold cutValuation
  split_ifs <;> omega

theorem cut_local_prime_correction (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (p v : ℕ) :
    (d.cut sites k hk).localPrimeCorrection p v =
      d.localPrimeCorrection p (d.cutValuation sites k p v) := by
  simp only [localPrimeCorrection, cut, PartiallyActiveFactors.cut,
    ne_eq, d.cutValuation_eq_zero_iff sites k hk]
  rfl

theorem cut_local_prime_correction_outside (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    {p : ℕ} (hp : Nat.Prime p) (hout : p ∉ d.factors.S₀ ∪ sites) (v : ℕ) :
    (d.cut sites k hk).localPrimeCorrection p v = 0 := by
  rw [d.cut_local_prime_correction]
  have hS : p ∉ d.factors.S₀ := fun h => hout (mem_union_left _ h)
  have hsites : p ∉ sites := fun h => hout (mem_union_right _ h)
  apply d.local_prime_correction_ordinary_le_one hp hS
  simp only [cutValuation, hS, hsites, or_self, ↓reduceIte]
  exact min_le_right _ _

theorem cut_local_height_correction_finite (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (d.cut sites k hk).localHeightCorrection n =
      ∑ p ∈ d.factors.S₀ ∪ sites,
        d.localPrimeCorrection p (d.cutValuation sites k p (n.factorization p)) := by
  let F := d.factors.S₀ ∪ sites
  let S := F ∪ n.primeFactors
  have hFprime : ∀ p ∈ F, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact d.factors.S₀_prime p hp
    · exact hprime p hp
  have hSprime : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hFprime p hp
    · exact Nat.prime_of_mem_primeFactors hp
  rw [(d.cut sites k hk).local_height_correction_eq_sum_superset S hSprime
    (subset_union_left.trans subset_union_left) n subset_union_right]
  calc
    _ = ∑ p ∈ F, (d.cut sites k hk).localPrimeCorrection p (n.factorization p) := by
      symm
      apply sum_subset subset_union_left
      intro p hp hnot
      exact d.cut_local_prime_correction_outside sites k hk (hSprime p hp) hnot _
    _ = _ := sum_congr rfl (fun p hp => d.cut_local_prime_correction sites k hk p _)

theorem unitMark_eq_prod_union (n : ℕ) :
    d.unitMark n = ∏ p ∈ d.factors.S₀ ∪ n.primeFactors, d.u p (n.factorization p) := by
  unfold unitMark
  rw [Nat.support_factorization, ← prod_union disjoint_sdiff_self_right]
  congr 1
  ext p
  simp only [mem_union, mem_sdiff]
  tauto

theorem unit_ordinary_le_one {p v : ℕ} (hp : Nat.Prime p)
    (hS : p ∉ d.factors.S₀) (hv : v ≤ 1) : d.u p v = 1 := by
  by_cases hz : v = 0
  · simpa only [hz] using (d.ordinary_zero p hp hS).2
  have hv1 : v = 1 := by omega
  by_cases hP : p ∈ d.factors.P₀
  · simpa only [hv1] using (d.ordinary_one_active p hP).2
  · simpa only [hv1] using (d.ordinary_one_inactive p hp hS hP).2

theorem cut_unitMark_finite (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (d.cut sites k hk).unitMark n =
      ∏ p ∈ d.factors.S₀ ∪ sites,
        d.u p (d.cutValuation sites k p (n.factorization p)) := by
  rw [(d.cut sites k hk).unitMark_eq_prod_union]
  change (∏ p ∈ d.factors.S₀ ∪ n.primeFactors,
    d.u p (d.cutValuation sites k p (n.factorization p))) = _
  apply prod_congr_of_eq_on_inter
  · intro p hp hnot
    have hS : p ∉ d.factors.S₀ := fun h => hnot (mem_union_left _ h)
    have hsites : p ∉ sites := fun h => hnot (mem_union_right _ h)
    have hpn : p ∈ n.primeFactors := (mem_union.mp hp).resolve_left hS
    apply d.unit_ordinary_le_one (Nat.prime_of_mem_primeFactors hpn) hS
    simp only [cutValuation, hS, hsites, or_self, ↓reduceIte]
    exact min_le_right _ _
  · intro p hp hnot
    have hS : p ∉ d.factors.S₀ := fun h => hnot (mem_union_left _ h)
    have hpn : p ∉ n.primeFactors := fun h => hnot (mem_union_right _ h)
    have hv : n.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hpn
    have hps : p ∈ sites := (mem_union.mp hp).resolve_left hS
    rw [hv, d.cutValuation_zero]
    exact (d.ordinary_zero p (hprime p hps) hS).2
  · intro p hp hp'
    rfl

def cutPeriod (sites : Finset ℕ) (k : ℕ) : ℕ :=
  t * valuationPeriod (d.factors.S₀ ∪ sites) k

theorem cutPeriod_pos (sites : Finset ℕ) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (k : ℕ) : 0 < d.cutPeriod sites k := by
  apply Nat.mul_pos (by have := d.one_le_t; omega)
  apply valuationPeriod_pos
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · exact d.factors.S₀_prime p hp
  · exact hprime p hp

theorem t_dvd_cutPeriod (sites : Finset ℕ) (k : ℕ) : t ∣ d.cutPeriod sites k :=
  dvd_mul_right _ _

theorem cutValuation_eq_of_modEq (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ)
    {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hp : p ∈ d.factors.S₀ ∪ sites)
    (hmod : Nat.ModEq (d.cutPeriod sites k) m n) :
    d.cutValuation sites k p (m.factorization p) =
      d.cutValuation sites k p (n.factorization p) := by
  have hp' : Nat.Prime p := by
    rcases mem_union.mp hp with hp | hp
    · exact d.factors.S₀_prime p hp
    · exact hprime p hp
  have hd : p ^ k ∣ d.cutPeriod sites k :=
    (pow_dvd_pow p (by omega : k ≤ k + 1)).trans
      ((dvd_prod_of_mem (fun p => p ^ (k + 1)) hp).trans (dvd_mul_left _ _))
  simpa only [cutValuation, if_pos (mem_union.mp hp)] using
    truncated_factorization_eq_of_modEq hp' hm hn (hmod.of_dvd hd)

theorem cut_marks_eq_of_modEq (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmod : Nat.ModEq (d.cutPeriod sites k) m n) :
    (d.cut sites k hk).localHeightCorrection m =
      (d.cut sites k hk).localHeightCorrection n ∧
    (d.cut sites k hk).unitMark m = (d.cut sites k hk).unitMark n := by
  constructor
  · rw [d.cut_local_height_correction_finite sites hprime k hk m,
      d.cut_local_height_correction_finite sites hprime k hk n]
    apply sum_congr rfl
    intro p hp
    rw [d.cutValuation_eq_of_modEq sites hprime k hm hn hp hmod]
  · rw [d.cut_unitMark_finite sites hprime k hk m,
      d.cut_unitMark_finite sites hprime k hk n]
    apply prod_congr rfl
    intro p hp
    rw [d.cutValuation_eq_of_modEq sites hprime k hm hn hp hmod]

/-- A positive representative gives a truly periodic function even at zero. -/
def cutRepresentative (sites : Finset ℕ) (k n : ℕ) : ℕ :=
  n % d.cutPeriod sites k + d.cutPeriod sites k

def periodicCutCorrection (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : ℤ :=
  (d.cut sites k hk).localHeightCorrection (d.cutRepresentative sites k n)

def periodicCutUnit (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : ℤ :=
  (d.cut sites k hk).unitMark (d.cutRepresentative sites k n)

theorem periodicCutCorrection_periodic (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) :
    Function.Periodic (d.periodicCutCorrection sites k hk) (d.cutPeriod sites k) := by
  intro n
  simp [periodicCutCorrection, cutRepresentative]

theorem periodicCutUnit_periodic (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) :
    Function.Periodic (d.periodicCutUnit sites k hk) (d.cutPeriod sites k) := by
  intro n
  simp [periodicCutUnit, cutRepresentative]

theorem periodicCut_marks_eq (sites : Finset ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (k : ℕ) (hk : 1 ≤ k)
    {n : ℕ} (hn : 0 < n) :
    d.periodicCutCorrection sites k hk n = (d.cut sites k hk).localHeightCorrection n ∧
      d.periodicCutUnit sites k hk n = (d.cut sites k hk).unitMark n := by
  apply d.cut_marks_eq_of_modEq sites hprime k hk
    (by have := d.cutPeriod_pos sites hprime k; unfold cutRepresentative; omega) hn.ne'
  change (n % d.cutPeriod sites k + d.cutPeriod sites k) % d.cutPeriod sites k =
    n % d.cutPeriod sites k
  simp

#print axioms cut_local_height_correction_finite
#print axioms cut_unitMark_finite
#print axioms cut_marks_eq_of_modEq
#print axioms periodicCut_marks_eq
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
