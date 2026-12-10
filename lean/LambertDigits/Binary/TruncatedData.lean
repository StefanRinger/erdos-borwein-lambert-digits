import LambertDigits.Binary.FiniteTruncation
import LambertDigits.Binary.Growth
import LambertDigits.Binary.TypeWeight

/-!
# The actual truncated coefficients, with constants independent of the cutoffs

Replacing an omitted local weight by one replaces its coefficient by the
baseline `a` at positive valuation. This stays inside GeneralLocalData with
the single growth constant `max K a`. In particular the truncated series
has integer coefficients and a polynomial majorant independent of P and k.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary
open FiniteEncoding

private theorem baseline_growth {a : ℕ} (ha : 2 ≤ a) {K : ℝ}
    (hK : (a : ℝ) ≤ K) (v : ℕ) :
    |(((a : ℤ) ^ (if v = 0 then 0 else 1) : ℤ) : ℝ)| ≤ K ^ v := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hK1 : 1 ≤ K := ha1.trans hK
  by_cases hv : v = 0
  · simp [hv]
  · simpa [hv, abs_of_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a)] using
      hK.trans (le_self_pow₀ hK1 hv)

/-- Literal truncation of the local weights, including exceptional valuation zero. -/
def GeneralLocalData.cut {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) : GeneralLocalData a where
  two_le_a := d.two_le_a
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  G := fun p v => if p ∈ sites ∧ v ≤ k then d.G p v
    else (a : ℤ) ^ (if v = 0 then 0 else 1)
  H := fun p v => if v ≤ k then d.H p v
    else (a : ℤ) ^ (if v = 0 then 0 else 1)
  G_zero := by
    intro p hp hpS
    by_cases hs : p ∈ sites <;> simp [hs, d.G_zero p hp hpS]
  G_one := by
    intro p hp hpS
    by_cases hs : p ∈ sites ∧ 1 ≤ k <;> simp [hs, d.G_one p hp hpS]
  H_zero := by
    intro p hp
    simpa using d.H_zero p hp
  K := max d.K (a : ℝ)
  two_le_K := d.two_le_K.trans (le_max_left _ _)
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hpS v
    by_cases hv : p ∈ sites ∧ v ≤ k
    · simp only [if_pos hv]
      exact (d.G_growth p hp hpS v).trans
        (pow_le_pow_left₀ (by have := d.two_le_K; linarith) (le_max_left _ _) v)
    · simp only [if_neg hv]
      exact baseline_growth d.two_le_a (le_max_right _ _) v
  H_growth := by
    intro p hp v
    by_cases hv : v ≤ k
    · simp only [if_pos hv]
      exact (d.H_growth p hp v).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := d.two_le_K; linarith) (le_max_left _ _) v)
        (by have := d.one_le_C p hp; linarith))
    · simp only [if_neg hv]
      exact (baseline_growth d.two_le_a (le_max_right _ _) v).trans
        (le_mul_of_one_le_left (pow_nonneg
          (by have := d.two_le_K; exact le_trans (by linarith) (le_max_left _ _)) v)
          (d.one_le_C p hp))

@[simp] theorem sourceType_cut {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k q n : ℕ) :
    sourceType (d.cut sites k) q n = sourceType d q n := rfl

@[simp] theorem typeDensity_cut {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k q : ℕ) (T : LocalType) :
    typeDensity (d.cut sites k) q T = typeDensity d q T := rfl

@[simp] theorem proxyRate_cut {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) (i : ProxyIndex r) :
    proxyRate (d.cut sites k) ψ i = proxyRate d ψ i := rfl

private theorem cut_fullLocalWeight_mem {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (k p v : ℕ) (hp : p ∈ sites) :
    fullLocalWeight (d.cut sites k) p v = retainedLocalWeight d k p v := by
  have ha : (a : ℚ) ≠ 0 := by exact_mod_cast (by have := d.two_le_a; omega : a ≠ 0)
  by_cases hpS : p ∈ d.S₀ <;> by_cases hv : v ≤ k <;>
    by_cases hv2 : 2 ≤ v <;> by_cases hz : v = 0 <;>
    simp [fullLocalWeight, retainedLocalWeight, GeneralLocalData.cut, hp, hpS, hv, hv2, hz, ha] at *

private theorem cut_fullLocalWeight_notMem {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (k p v : ℕ) (hp : p ∉ sites) (hpS : p ∉ d.S₀) :
    fullLocalWeight (d.cut sites k) p v = 1 := by
  have ha : (a : ℚ) ≠ 0 := by exact_mod_cast (by have := d.two_le_a; omega : a ≠ 0)
  by_cases hv2 : 2 ≤ v
  · have hz : v ≠ 0 := by omega
    simp [fullLocalWeight, GeneralLocalData.cut, hp, hpS, hv2, hz, ha]
  · simp [fullLocalWeight, GeneralLocalData.cut, hpS, hv2]

/-- The new local-data coefficient is exactly the manuscript's `a^omega W_{P,k}`. -/
theorem typeWeight_cut_source {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k q n : ℕ) (hS : d.S₀ ⊆ sites) :
    typeWeight (d.cut sites k) (sourceType d q n) = retainedWeight d sites k n := by
  rw [← sourceType_cut d sites k q n, typeWeight_source_union, retainedWeight]
  apply prod_congr_of_eq_on_inter
  · intro p hp hnot
    exact cut_fullLocalWeight_notMem d k p (n.factorization p) hnot
      (fun hpS => hnot (hS hpS))
  · intro p hp hnot
    have hpS : p ∉ d.S₀ := fun h => hnot (mem_union.mpr (Or.inl h))
    have hpval : p ∉ n.factorization.support := fun h => hnot (mem_union.mpr (Or.inr h))
    have hv : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpval
    simp [retainedLocalWeight, hv, hpS]
  · intro p hp hp'
    exact cut_fullLocalWeight_mem d k p (n.factorization p) hp'

theorem cut_coeff_eq {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k n : ℕ) (hS : d.S₀ ⊆ sites) :
    ((d.cut sites k).coeff n : ℚ) =
      (a : ℚ) ^ LambertDigits.Digits.Laws.omega n * retainedWeight d sites k n := by
  rw [omega_eq_support_card, ← typeWeight_cut_source d sites k 1 n hS,
    ← sourceType_cut d sites k 1 n, mul_comm]
  exact (typeWeight_source_mul_pow (d.cut sites k) 1 n).symm

/-- The majorant has no dependence on the finite sites or valuation cutoff. -/
theorem cut_coeff_polynomial_bound {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    |((d.cut sites k).coeff n : ℝ)| ≤ exceptionalGrowthConstant d *
      (n : ℝ) ^ ⌈max d.K (a : ℝ)⌉₊ :=
  (d.cut sites k).polynomial_bound hn

#print axioms GeneralLocalData.cut
#print axioms typeWeight_cut_source
#print axioms cut_coeff_eq
#print axioms cut_coeff_polynomial_bound

end LambertDigits.Binary
