import LambertDigits.Binary.Foundations
import LambertDigits.Binary.FiniteEncoding

/-! # The retained weights are decoded from the finite artificial mark

For a finite set of sites and a valuation cutoff, this is the literal
`W_{P,k}` of Section: retain all exceptional factors, including valuation
zero, up to the cutoff; retain ordinary repeated-prime factors up to the
cutoff; replace all other factors by one. In the paper the sites are the
primes at most `P` and contain `S₀`.

These weights are allowed to vanish or have either sign. No character of the
original impure weight is used, and no hitting or limit theorem is asserted.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Binary.FiniteEncoding

def retainedLocalWeight {a : ℕ} (d : GeneralLocalData a) (k p v : ℕ) : ℚ :=
  if v ≤ k then
    if p ∈ d.S₀ then (d.H p v : ℚ) / (a : ℚ) ^ (if v = 0 then 0 else 1)
    else if 2 ≤ v then (d.G p v : ℚ) / a else 1
  else 1

def retainedWeight {a : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k n : ℕ) : ℚ :=
  ∏ p ∈ sites, retainedLocalWeight d k p (n.factorization p)

def categoryWeight {a : ℕ} (d : GeneralLocalData a) (k p : ℕ)
    (b : ValuationCategory d.S₀ k p) : ℚ :=
  if p ∈ d.S₀ then
    if b.val ≤ k then (d.H p b.val : ℚ) / (a : ℚ) ^ (if b.val = 0 then 0 else 1)
    else 1
  else
    if b.val = 0 ∨ b.val = k then 1 else (d.G p (b.val + 1) : ℚ) / a

theorem categoryWeight_valuationCategory {a : ℕ} (d : GeneralLocalData a)
    (k p v : ℕ) :
    categoryWeight d k p (valuationCategory d.S₀ k p v) = retainedLocalWeight d k p v := by
  by_cases hp : p ∈ d.S₀
  · by_cases hv : v ≤ k
    · have hmin : min v (k + 1) = v := by omega
      simp [categoryWeight, retainedLocalWeight, valuationCategory, hp, hv, hmin]
    · have hmin : min v (k + 1) = k + 1 := by omega
      simp [categoryWeight, retainedLocalWeight, valuationCategory, hp, hv, hmin]
  · by_cases hvsmall : v ≤ 1
    · have hsub : v - 1 = 0 := by omega
      have hnot : ¬ 2 ≤ v := by omega
      simp [categoryWeight, retainedLocalWeight, valuationCategory, hp, hsub, hnot]
    · by_cases hvlarge : k < v
      · have hmin : min (v - 1) k = k := by omega
        have hvk : ¬ v ≤ k := by omega
        simp [categoryWeight, retainedLocalWeight, valuationCategory, hp, hvk, hmin]
      · have hvk : v ≤ k := by omega
        have hv2 : 2 ≤ v := by omega
        have hmin : min (v - 1) k = v - 1 := by omega
        have hne0 : v - 1 ≠ 0 := by omega
        have hnek : v - 1 ≠ k := by omega
        have hvsub : v - 1 + 1 = v := by omega
        simp [categoryWeight, retainedLocalWeight, valuationCategory, hp, hvk, hv2,
          hmin, hne0, hnek, hvsub]

def weightOnConfig {a : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k : ℕ)
    (x : FiniteValuationConfig sites d.S₀ k) : ℚ :=
  ∏ p : sites, categoryWeight d k p.val (x p)

theorem weightOnConfig_source {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k n : ℕ) :
    weightOnConfig d sites k (finiteValuationConfig sites d.S₀ k n) =
      retainedWeight d sites k n := by
  simp only [weightOnConfig, finiteValuationConfig, categoryWeight_valuationCategory,
    retainedWeight]
  exact Finset.prod_coe_sort sites (fun p => retainedLocalWeight d k p (n.factorization p))

theorem retainedWeight_eq_of_code_mod {a c B k m n : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (tags : PrimeTags (ValuationActiveTag sites d.S₀ k) c)
    (hB : 2 ≤ B)
    (hcode : valuationCode tags m % B ^ tags.bound = valuationCode tags n % B ^ tags.bound) :
    retainedWeight d sites k m = retainedWeight d sites k n := by
  rw [← weightOnConfig_source d sites k m, ← weightOnConfig_source d sites k n,
    (valuationCode_mod_eq_iff tags hB m n).mp hcode]

theorem decode_retainedWeight {a c B k n : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} (tags : PrimeTags (ValuationActiveTag sites d.S₀ k) c)
    (hB : 2 ≤ B) :
    (decodeResidue tags B (valuationCode tags n % B ^ tags.bound)).map
      (weightOnConfig d sites k) = some (retainedWeight d sites k n) := by
  rw [decodeResidue_valuationCode tags hB]
  simp only [Option.map_some, weightOnConfig_source]

theorem retainedWeight_finite_range {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) : (Set.range (retainedWeight d sites k)).Finite := by
  refine (Set.finite_range (weightOnConfig d sites k)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨finiteValuationConfig sites d.S₀ k n, weightOnConfig_source d sites k n⟩

theorem retainedWeight_bounded {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) :
    ∃ M : ℚ, 0 < M ∧ ∀ n : ℕ, |retainedWeight d sites k n| ≤ M := by
  classical
  let M : ℚ := 1 + ∑ x : FiniteValuationConfig sites d.S₀ k, |weightOnConfig d sites k x|
  have hsum : 0 ≤ ∑ x : FiniteValuationConfig sites d.S₀ k, |weightOnConfig d sites k x| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨M, by dsimp [M]; linarith, ?_⟩
  intro n
  rw [← weightOnConfig_source d sites k n]
  have hs := Finset.single_le_sum (fun x (_ : x ∈ Finset.univ) =>
    abs_nonneg (weightOnConfig d sites k x))
    (Finset.mem_univ (finiteValuationConfig sites d.S₀ k n))
  dsimp [M]
  linarith

/-- Multiplying each retained local factor by `a` gives this integer. -/
def retainedLocalNumerator {a : ℕ} (d : GeneralLocalData a) (k p v : ℕ) : ℤ :=
  if v ≤ k then
    if p ∈ d.S₀ then if v = 0 then (a : ℤ) * d.H p v else d.H p v
    else if 2 ≤ v then d.G p v else a
  else a

theorem retainedLocalWeight_mul_a {a : ℕ} (d : GeneralLocalData a) (k p v : ℕ) :
    (a : ℚ) * retainedLocalWeight d k p v = (retainedLocalNumerator d k p v : ℚ) := by
  have ha : (a : ℚ) ≠ 0 := by
    have han : a ≠ 0 := by have := d.two_le_a; omega
    exact_mod_cast han
  by_cases hv : v ≤ k
  · by_cases hp : p ∈ d.S₀
    · by_cases hz : v = 0
      · simp [retainedLocalWeight, retainedLocalNumerator, hv, hp, hz]
      · simp [retainedLocalWeight, retainedLocalNumerator, hv, hp, hz] <;> field_simp
    · by_cases hv2 : 2 ≤ v
      · simp [retainedLocalWeight, retainedLocalNumerator, hv, hp, hv2] <;> field_simp
      · simp [retainedLocalWeight, retainedLocalNumerator, hv, hp, hv2]
  · simp [retainedLocalWeight, retainedLocalNumerator, hv]

def retainedNumerator {a : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k n : ℕ) : ℤ :=
  ∏ p ∈ sites, retainedLocalNumerator d k p (n.factorization p)

/-- A denominator is uniform in the source integer at every fixed cutoff. -/
theorem retainedWeight_common_denominator {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k n : ℕ) :
    (a : ℚ) ^ sites.card * retainedWeight d sites k n =
      (retainedNumerator d sites k n : ℚ) := by
  calc
    _ = ∏ p ∈ sites, (a : ℚ) * retainedLocalWeight d k p (n.factorization p) := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, retainedWeight]
    _ = _ := by simp only [retainedLocalWeight_mul_a, retainedNumerator, Int.cast_prod]

/-- In resonant bases the common denominator can be taken to be a power of
`B=c^r`; no absolute first moment of the untruncated weight is required. -/
theorem retainedWeight_base_denominator {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (hr : 1 ≤ r) :
    ∃ b : ℕ, ∃ numerator : ℕ → ℤ, ∀ n : ℕ,
      ((c ^ r : ℕ) : ℚ) ^ b * retainedWeight d sites k n = (numerator n : ℚ) := by
  let b : ℕ := t * sites.card
  have hexp : r * b = (r - 1) * b + b := by
    simpa only [Nat.add_mul, Nat.one_mul] using
      (congrArg (fun z : ℕ => z * b) (Nat.sub_add_cancel hr)).symm
  have hpow : ((c ^ r : ℕ) : ℚ) ^ b =
      (c : ℚ) ^ ((r - 1) * b) * ((c ^ t : ℕ) : ℚ) ^ sites.card := by
    simp only [Nat.cast_pow, ← pow_mul, ← pow_add]
    rw [hexp]
  refine ⟨b, fun n => (c : ℤ) ^ ((r - 1) * b) * retainedNumerator d sites k n, ?_⟩
  intro n
  rw [hpow, mul_assoc, retainedWeight_common_denominator]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]

#print axioms categoryWeight_valuationCategory
#print axioms decode_retainedWeight
#print axioms retainedWeight_finite_range
#print axioms retainedWeight_bounded
#print axioms retainedWeight_common_denominator
#print axioms retainedWeight_base_denominator

end LambertDigits.Binary.FiniteEncoding
