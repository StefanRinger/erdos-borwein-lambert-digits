import LambertDigits.Certificates.E2PrimeModel
import LambertDigits.Certificates.E2PrimeModelInsert
import LambertDigits.Certificates.E2PrimeTail

/-! Extending the prime family while retaining only valuations zero and one.
This produces a multiplicative lower bound for the true mark law. -/

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- The two valuation atoms with mark one sum to `1-p⁻²`. -/
theorem e2LocalPrimeWeight_zero_add_one (p : ℕ) (hp : 1 ≤ p) :
    e2LocalPrimeWeight p 0 + e2LocalPrimeWeight p 1 = 1 - 1 / (p : ℚ) ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  unfold e2LocalPrimeWeight
  rw [Nat.cast_sub hp]
  push_cast
  field_simp
  ring

/-- Adding a prime can retain both valuations zero and one without changing the
mark of any previous valuation tuple. -/
theorem e2LowerMarkMass_insert_ge (S : Finset ℕ) (H p u : ℕ)
    (hpS : p ∉ S) (hH : 2 ≤ H) (hp : 1 ≤ p) :
    (1 - 1 / (p : ℚ) ^ 2) * e2LowerMarkMass S H u ≤
      e2LowerMarkMass (insert p S) H u := by
  classical
  let z : Fin H := ⟨0, by omega⟩
  let o : Fin H := ⟨1, by omega⟩
  let F : Fin H → ℚ := fun v =>
    ∑ a : ↥S → Fin H,
      if ordCompl[2] (v.val + 1) * e2PrimeTupleMark S H a = u then
        e2LocalPrimeWeight p v.val * (∏ q : ↥S, e2LocalPrimeWeight q.val (a q).val)
      else 0
  have hF (v : Fin H) : 0 ≤ F v := by
    apply sum_nonneg
    intro a ha
    split_ifs
    · exact mul_nonneg (e2LocalPrimeWeight_nonneg p v.val)
        (prod_nonneg fun q _ => e2LocalPrimeWeight_nonneg q.val (a q).val)
    · exact le_rfl
  have hmark (v : Fin H) (hv : ordCompl[2] (v.val + 1) = 1) :
      F v = e2LocalPrimeWeight p v.val * e2LowerMarkMass S H u := by
    simp only [F, hv, one_mul, e2LowerMarkMass, mul_sum, mul_ite, mul_zero]
  have hz : ordCompl[2] (z.val + 1) = 1 := by norm_num [z]
  have ho : ordCompl[2] (o.val + 1) = 1 := by
    simpa [o] using (Nat.ordCompl_self_pow (p := 2) (k := 1) Nat.prime_two)
  have hzo : z ≠ o := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [z, o] at hv
  rw [e2LowerMarkMass_insert S H p u hpS]
  change _ ≤ ∑ v : Fin H, F v
  calc
    _ = F z + F o := by
      rw [hmark z hz, hmark o ho, ← add_mul]
      simp only [z, o]
      rw [e2LocalPrimeWeight_zero_add_one p hp]
    _ = ∑ v ∈ ({z, o} : Finset (Fin H)), F v := by simp [hzo]
    _ ≤ ∑ v : Fin H, F v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hF v)

/-- Each retained unit-mark factor is nonnegative. -/
theorem e2UnitPrimeFactor_nonneg (p : ℕ) (hp : 1 ≤ p) :
    (0 : ℚ) ≤ 1 - 1 / (p : ℚ) ^ 2 := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hs : (1 : ℚ) ≤ (p : ℚ)^2 := by nlinarith
  have hi : (1 : ℚ) / (p : ℚ)^2 ≤ 1 := by
    exact (div_le_one (by positivity : (0 : ℚ) < (p : ℚ)^2)).mpr hs
  linarith

/-- Uniform lower mass retained when adjoining a disjoint finite prime family. -/
theorem e2LowerMarkMass_union_ge (S R : Finset ℕ) (H u : ℕ)
    (hdis : Disjoint S R) (hH : 2 ≤ H) (hR : ∀ p ∈ R, 1 ≤ p) :
    (∏ p ∈ R, (1 - 1 / (p : ℚ)^2)) * e2LowerMarkMass S H u ≤
      e2LowerMarkMass (S ∪ R) H u := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hpR ih =>
      have hp : 1 ≤ p := hR p (by simp)
      have hRS : Disjoint S R := hdis.mono_right (subset_insert p R)
      have hRR : ∀ q ∈ R, 1 ≤ q := fun q hq => hR q (by simp [hq])
      have hpS : p ∉ S := by
        intro hpS
        exact (Finset.disjoint_left.mp hdis hpS) (by simp)
      have hpU : p ∉ S ∪ R := by simp [hpS, hpR]
      rw [prod_insert hpR, Finset.union_insert]
      calc
        _ = (1 - 1 / (p : ℚ)^2) *
            ((∏ q ∈ R, (1 - 1 / (q : ℚ)^2)) * e2LowerMarkMass S H u) := by ring
        _ ≤ (1 - 1 / (p : ℚ)^2) * e2LowerMarkMass (S ∪ R) H u :=
          mul_le_mul_of_nonneg_left (ih hRS hRR) (e2UnitPrimeFactor_nonneg p hp)
        _ ≤ _ := e2LowerMarkMass_insert_ge (S ∪ R) H p u hpU hH hp

/-- A finite product of numbers `1-f(p)` dominates `1-∑f(p)` whenever
`0≤f(p)≤1`. -/
theorem e2One_sub_sum_le_prod (R : Finset ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ p ∈ R, 0 ≤ f p) (hf1 : ∀ p ∈ R, f p ≤ 1) :
    1 - ∑ p ∈ R, f p ≤ ∏ p ∈ R, (1 - f p) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hpR ih =>
      have hp0 := hf0 p (by simp)
      have hp1 := hf1 p (by simp)
      have hR0 : ∀ q ∈ R, 0 ≤ f q := fun q hq => hf0 q (by simp [hq])
      have hR1 : ∀ q ∈ R, f q ≤ 1 := fun q hq => hf1 q (by simp [hq])
      have hsum : 0 ≤ ∑ q ∈ R, f q := sum_nonneg hR0
      have hi := mul_le_mul_of_nonneg_left (ih hR0 hR1) (sub_nonneg.mpr hp1)
      rw [sum_insert hpR, prod_insert hpR]
      nlinarith

/-- The loss from extra primes is at most the integer square tail `1/K`. -/
theorem e2ExtraPrimeProduct_ge (K N : ℕ) (hK : 1 ≤ K) :
    1 - 1 / (K : ℝ) ≤
      ∏ p ∈ (N.primesLE \ K.primesLE), (1 - 1 / (p : ℝ)^2) := by
  let R := N.primesLE \ K.primesLE
  have hsum : (∑ p ∈ R, (1 : ℝ) / (p : ℝ)^2) ≤ 1 / (K : ℝ) :=
    e2PrimeTail_sum_le K N hK
  have hprod := e2One_sub_sum_le_prod R (fun p => 1 / (p : ℝ)^2)
    (fun p _ => by positivity) (fun p hp => by
      have hp1 : (1 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).one_le
      apply (div_le_one (by positivity : (0 : ℝ) < (p : ℝ)^2)).mpr
      nlinarith)
  exact (sub_le_sub_left hsum 1).trans hprod

/-- Every sufficiently long periodic law retains all small-prime lower weights,
up to the explicit factor `1-1/K`; the estimate is uniform in `N`. -/
theorem e2LowerMarkMass_scaled_le_periodicMarkLaw (K N H u : ℕ)
    (hKN : K ≤ N) (hK : 1 ≤ K) (hH : 2 ≤ H) (hHN : H ≤ 2 * N + 2) :
    (1 - 1 / (K : ℝ)) * (e2LowerMarkMass K.primesLE H u : ℝ) ≤
      (periodicMarkLaw N).real {u} := by
  classical
  have hsub : K.primesLE ⊆ N.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primesLE hp).trans hKN, Nat.prime_of_mem_primesLE hp⟩
  have hdis : Disjoint K.primesLE (N.primesLE \ K.primesLE) := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact (mem_sdiff.mp hp').2 hp
  have hR : ∀ p ∈ N.primesLE \ K.primesLE, 1 ≤ p := by
    intro p hp
    exact (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).one_le
  have hext := e2LowerMarkMass_union_ge K.primesLE (N.primesLE \ K.primesLE)
    H u hdis hH hR
  rw [union_sdiff_of_subset hsub] at hext
  have hextR : (∏ p ∈ N.primesLE \ K.primesLE, (1 - 1 / (p : ℝ)^2)) *
      (e2LowerMarkMass K.primesLE H u : ℝ) ≤ (e2LowerMarkMass N.primesLE H u : ℝ) := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hext
    simpa only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_div,
      Rat.cast_pow, Rat.cast_natCast] using hcast
  have hmass : (0 : ℝ) ≤ (e2LowerMarkMass K.primesLE H u : ℝ) := by
    exact_mod_cast e2LowerMarkMass_nonneg K.primesLE H u
  exact ((mul_le_mul_of_nonneg_right (e2ExtraPrimeProduct_ge K N hK) hmass).trans hextR).trans
    (e2LowerMarkMass_le_periodicMarkLaw N H u hHN)

#print axioms e2LowerMarkMass_insert_ge
#print axioms e2LowerMarkMass_scaled_le_periodicMarkLaw

end LambertDigits.Certificates
