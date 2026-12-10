import LambertDigits.Certificates.E2FinePrimeConvolution

/-! Six-state lower weights for products of marks one and three. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- The three valuation atoms 0, 1, 2 provide the sparse exact update. -/
theorem e2LargePrimeExactStep_le (B : Finset ℕ) (p j : ℕ) (hpB : p ∉ B) :
    (e2LocalPrimeWeight p 0 + e2LocalPrimeWeight p 1) *
        e2LowerMarkMass B 64 (3 ^ j) +
      (if 0 < j then e2LocalPrimeWeight p 2 * e2LowerMarkMass B 64 (3 ^ (j - 1)) else 0) ≤
      e2LowerMarkMass (insert p B) 64 (3 ^ j) := by
  classical
  let F : Fin 64 → ℚ := fun v =>
    ∑ a : ↥B → Fin 64,
      if ordCompl[2] (v.val + 1) * e2PrimeTupleMark B 64 a = 3 ^ j then
        e2LocalPrimeWeight p v.val * (∏ q : ↥B, e2LocalPrimeWeight q.val (a q).val)
      else 0
  have hF (v : Fin 64) : 0 ≤ F v := by
    apply sum_nonneg
    intro a ha
    split_ifs
    · exact mul_nonneg (e2LocalPrimeWeight_nonneg p v.val)
        (prod_nonneg fun q _ => e2LocalPrimeWeight_nonneg q.val (a q).val)
    · exact le_rfl
  have hmark (v : Fin 64) (hv : ordCompl[2] (v.val + 1) = 1) :
      F v = e2LocalPrimeWeight p v.val * e2LowerMarkMass B 64 (3 ^ j) := by
    simp only [F, hv, one_mul, e2LowerMarkMass, mul_sum, mul_ite, mul_zero]
  have hz : ordCompl[2] ((0 : Fin 64).val + 1) = 1 := by norm_num
  have ho : ordCompl[2] ((1 : Fin 64).val + 1) = 1 := by
    simpa using (Nat.ordCompl_self_pow (p := 2) (k := 1) Nat.prime_two)
  have htmark : ordCompl[2] ((2 : Fin 64).val + 1) = 3 := by
    exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 3 Nat.prime_two).mpr (Or.inr (by decide))
  have ht : F 2 = if 0 < j then
      e2LocalPrimeWeight p 2 * e2LowerMarkMass B 64 (3 ^ (j - 1)) else 0 := by
    by_cases hj : 0 < j
    · rw [if_pos hj]
      have hpow : 3 * 3 ^ (j - 1) = 3 ^ j := by
        calc
          _ = 3 ^ ((j - 1) + 1) := by rw [pow_succ]; omega
          _ = _ := by congr 1; omega
      have hi (m : ℕ) : 3 * m = 3 ^ j ↔ m = 3 ^ (j - 1) := by omega
      simp only [F, htmark]
      simp_rw [hi]
      simp only [e2LowerMarkMass, mul_sum, mul_ite, mul_zero]
      rfl
    · have hj0 : j = 0 := by omega
      rw [if_neg hj]
      simp only [F, htmark, hj0, pow_zero]
      apply sum_eq_zero
      intro a ha
      rw [if_neg (by omega : 3 * e2PrimeTupleMark B 64 a ≠ 1)]
  rw [e2LowerMarkMass_insert B 64 p (3 ^ j) hpB]
  change _ ≤ ∑ v : Fin 64, F v
  calc
    _ = F 0 + F 1 + F 2 := by rw [hmark 0 hz, hmark 1 ho, ht]; simp; ring
    _ = ∑ v ∈ ({0, 1, 2} : Finset (Fin 64)), F v := by
      have h01 : (0 : Fin 64) ≠ 1 := by decide
      have h02 : (0 : Fin 64) ≠ 2 := by decide
      have h12 : (1 : Fin 64) ≠ 2 := by decide
      simp [h01, h02, h12, add_assoc]
    _ ≤ ∑ v : Fin 64, F v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hF v)

/-- Natural division supplies the only rounding inequality in the sparse update. -/
theorem e2GridRoundTwo_le (S a b x y : ℕ) (hS : 0 < S) :
    (((a * x + b * y) / S : ℕ) : ℚ) / S ≤
      ((a : ℚ) / S) * ((x : ℚ) / S) + ((b : ℚ) / S) * ((y : ℚ) / S) := by
  have h' : (((a * x + b * y) / S : ℕ) : ℚ) * S ≤ ((a * x + b * y : ℕ) : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (a * x + b * y) S
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  calc
    _ ≤ ((a * x + b * y : ℕ) : ℚ) / (S : ℚ)^2 := by
      apply (div_le_div_iff₀ hS' (pow_pos hS' 2)).mpr
      simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right h' hS'.le
    _ = _ := by push_cast; rw [add_div]; simp only [div_mul_div_comm, pow_two]

theorem e2LargePrimeOne_le (S p : ℕ) (hS : 0 < S) (hp : 0 < p) :
    (e2LargePrimeOne S p : ℚ) / S ≤ e2LocalPrimeWeight p 0 + e2LocalPrimeWeight p 1 := by
  have h0 := e2RoundedPrimeAtom_le S p 0 hS hp
  have h1 := e2RoundedPrimeAtom_le S p 1 hS hp
  simpa [e2LargePrimeOne, Nat.cast_add, add_div] using add_le_add h0 h1

theorem e2LargePrimeThree_le (S p : ℕ) (hS : 0 < S) (hp : 0 < p) :
    (e2LargePrimeThree S p : ℚ) / S ≤ e2LocalPrimeWeight p 2 := by
  simpa [e2LargePrimeThree] using e2RoundedPrimeAtom_le S p 2 hS hp

/-- The six-state integer update is a lower weight for insertion in the exact
valuation histogram. -/
theorem e2LargePrimeStep_le (S p : ℕ) (hS : 0 < S) (hp : 0 < p)
    (B : Finset ℕ) (hpB : p ∉ B) (w : Fin 6 → ℕ)
    (hw : ∀ j : Fin 6, e2GridWeight S 5 w j ≤ e2LowerMarkMass B 64 (3 ^ j.val))
    (j : Fin 6) :
    e2GridWeight S 5 (e2LargePrimeStep S p w) j ≤
      e2LowerMarkMass (insert p B) 64 (3 ^ j.val) := by
  have hcur := mul_le_mul (e2LargePrimeOne_le S p hS hp) (hw j)
    (e2GridWeight_nonneg S 5 w j)
    (add_nonneg (e2LocalPrimeWeight_nonneg p 0) (e2LocalPrimeWeight_nonneg p 1))
  have hprev : ((e2LargePrimeThree S p : ℚ) / S) *
      ((e2LargePrimePrev w j : ℚ) / S) ≤
      if 0 < j.val then e2LocalPrimeWeight p 2 *
        e2LowerMarkMass B 64 (3 ^ (j.val - 1)) else 0 := by
    by_cases hj : 0 < j.val
    · rw [if_pos hj]
      simp only [e2LargePrimePrev, dif_pos hj]
      exact mul_le_mul (e2LargePrimeThree_le S p hS hp) (hw ⟨j.val - 1, by omega⟩)
        (e2GridWeight_nonneg S 5 w _) (e2LocalPrimeWeight_nonneg p 2)
    · simp [e2LargePrimePrev, hj]
  calc
    _ ≤ ((e2LargePrimeOne S p : ℚ) / S) * ((w j : ℚ) / S) +
        ((e2LargePrimeThree S p : ℚ) / S) * ((e2LargePrimePrev w j : ℚ) / S) :=
      e2GridRoundTwo_le S (e2LargePrimeOne S p) (e2LargePrimeThree S p)
        (w j) (e2LargePrimePrev w j) hS
    _ ≤ _ := (add_le_add hcur hprev).trans (e2LargePrimeExactStep_le B p j.val hpB)

/-- A whole duplicate-free sparse large-prime fold lies below the exact CRT
histogram on its prime family. -/
theorem e2LargePrimeGridFold_le (S : ℕ) (hS : 0 < S) (ps : List ℕ)
    (hnd : ps.Nodup) (hpos : ∀ p ∈ ps, 0 < p) (j : Fin 6) :
    e2GridWeight S 5 (e2LargePrimeGridFold S ps) j ≤
      e2LowerMarkMass ps.toFinset 64 (3 ^ j.val) := by
  induction ps generalizing j with
  | nil =>
      rw [List.toFinset_nil, e2LowerMarkMass_empty]
      have hS0 : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
      simp only [e2LargePrimeGridFold, List.foldr_nil, e2GridWeight]
      by_cases hj : j.val = 0
      · simp [hj, hS0]
      · have hpow : 1 ≠ 3 ^ j.val := (Nat.one_lt_pow hj (by decide)).ne
        simp [hj, hpow]
  | cons p ps ih =>
      obtain ⟨hpnot, hndps⟩ := List.nodup_cons.mp hnd
      have hp : 0 < p := hpos p (by simp)
      have hposps : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (by simp [hq])
      have hpnot' : p ∉ ps.toFinset := by simpa using hpnot
      have hstep := e2LargePrimeStep_le S p hS hp ps.toFinset hpnot'
        (e2LargePrimeGridFold S ps) (ih hndps hposps) j
      simpa only [e2LargePrimeGridFold, List.foldr_cons, List.toFinset_cons] using hstep

#print axioms e2LargePrimeExactStep_le
#print axioms e2LargePrimeGridFold_le

end LambertDigits.Certificates
