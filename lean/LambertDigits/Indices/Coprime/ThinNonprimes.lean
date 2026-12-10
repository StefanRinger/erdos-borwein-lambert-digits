import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Prime.Basic

/-! # Thin nonprime indices with bounded prime multiplicities

The finite-subset formulation of a multiplicity bound remains correct for
arbitrary sets; it does not silently assign cardinality zero to an infinite
fiber. The indices zero and one are treated separately.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Indices.Coprime

/-- Every prime divides at most the prescribed number of members of `A`.
The condition is expressed on all finite subsets of the divisibility fiber. -/
def PrimeMultiplicityBound (A : Set ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ s : Finset ℕ,
    (∀ n ∈ s, n ∈ A ∧ p ∣ n) → s.card ≤ K p

/-- The nonprime elements other than zero and one contribute at most the
convergent sum of prime multiplicities divided by prime squares. -/
theorem composite_reciprocal_sum_le (A : Set ℕ) (K : ℕ → ℕ)
    (hK : PrimeMultiplicityBound A K)
    (hs : Summable (fun p : ℕ => if p.Prime then (K p : ℝ) / (p : ℝ) ^ 2 else 0))
    (s : Finset ℕ) :
    (∑ n ∈ s, if n ∈ A ∧ ¬ n.Prime ∧ n ≠ 1 ∧ n ≠ 0 then (1 : ℝ) / n else 0) ≤
      ∑' p : ℕ, if p.Prime then (K p : ℝ) / (p : ℝ) ^ 2 else 0 := by
  let t := s.filter (fun n => n ∈ A ∧ ¬ n.Prime ∧ n ≠ 1 ∧ n ≠ 0)
  have hprime (p : ℕ) (hp : p ∈ t.image Nat.minFac) : p.Prime := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact Nat.minFac_prime (mem_filter.mp hn).2.2.2.1
  have hfiber (p : ℕ) (hp : p ∈ t.image Nat.minFac) :
      (∑ n ∈ t.filter (fun n => Nat.minFac n = p), (1 : ℝ) / n) ≤
        (K p : ℝ) / (p : ℝ) ^ 2 := by
    have hp0 : 0 < (p : ℝ) ^ 2 := pow_pos (by exact_mod_cast (hprime p hp).pos) _
    have hcard : (t.filter (fun n => Nat.minFac n = p)).card ≤ K p := by
      apply hK p (hprime p hp)
      intro n hn
      rcases mem_filter.mp hn with ⟨hnt, heq⟩
      exact ⟨(mem_filter.mp hnt).2.1, heq ▸ Nat.minFac_dvd n⟩
    calc
      _ ≤ ∑ _n ∈ t.filter (fun n => Nat.minFac n = p), (1 : ℝ) / (p : ℝ) ^ 2 := by
        apply sum_le_sum
        intro n hn
        rcases mem_filter.mp hn with ⟨hnt, heq⟩
        have hninfo := (mem_filter.mp hnt).2
        have hsquare : (p : ℝ) ^ 2 ≤ n := by
          exact_mod_cast heq ▸ Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hninfo.2.2.2) hninfo.2.1
        exact one_div_le_one_div_of_le hp0 hsquare
      _ = ((t.filter (fun n => Nat.minFac n = p)).card : ℝ) * (1 / (p : ℝ) ^ 2) := by simp
      _ ≤ (K p : ℝ) * (1 / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ n ∈ t, (1 : ℝ) / n := by simp [t, sum_filter]
    _ = ∑ p ∈ t.image Nat.minFac, ∑ n ∈ t.filter (fun n => Nat.minFac n = p),
          (1 : ℝ) / n :=
      (sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem Nat.minFac hn) _).symm
    _ ≤ ∑ p ∈ t.image Nat.minFac,
          if p.Prime then (K p : ℝ) / (p : ℝ) ^ 2 else 0 := by
      apply sum_le_sum
      intro p hp
      simpa only [if_pos (hprime p hp)] using hfiber p hp
    _ ≤ _ := hs.sum_le_tsum _ (fun p _ => by split_ifs <;> positivity)

/-- `rem:erdos257`: bounded prime multiplicities with a convergent
square-reciprocal majorant make the nonprime part of the index set thin.
-/
theorem nonprime_reciprocals_summable (A : Set ℕ) (K : ℕ → ℕ)
    (hK : PrimeMultiplicityBound A K)
    (hs : Summable (fun p : ℕ => if p.Prime then (K p : ℝ) / (p : ℝ) ^ 2 else 0)) :
    Summable (fun n : ℕ => if n ∈ A ∧ ¬ n.Prime then (1 : ℝ) / n else 0) := by
  have hc : Summable (fun n : ℕ =>
      if n ∈ A ∧ ¬ n.Prime ∧ n ≠ 1 ∧ n ≠ 0 then (1 : ℝ) / n else 0) := by
    apply summable_of_sum_le (fun n => by split_ifs <;> positivity)
    exact composite_reciprocal_sum_le A K hK hs
  have hfinite : Summable (fun n : ℕ => if n = 1 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 1 (1 : ℝ)).summable
  apply (hfinite.add hc).of_nonneg_of_le
  · intro n
    split_ifs <;> positivity
  · intro n
    by_cases h0 : n = 0
    · subst n; simp
    by_cases h1 : n = 1
    · subst n
      by_cases ha : 1 ∈ A <;> simp [ha, Nat.not_prime_one]
    by_cases hA : n ∈ A <;> by_cases hp : n.Prime <;> simp [h0, h1, hA, hp]

/-- A constant prime-multiplicity bound has a summable square-reciprocal
majorant, by the ordinary convergent square-reciprocal series. -/
theorem constant_prime_square_majorant_summable (K : ℕ) :
    Summable (fun p : ℕ => if p.Prime then (K : ℝ) / (p : ℝ) ^ 2 else 0) := by
  have h := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
    (K : ℝ)).indicator {p : ℕ | p.Prime}
  apply h.congr
  intro p
  by_cases hp : p.Prime <;> simp [hp, div_eq_mul_inv]

/-- In a pairwise coprime set a prime cannot divide two distinct members. -/
theorem primeMultiplicityBound_of_pairwise_coprime (A : Set ℕ)
    (hA : A.Pairwise Nat.Coprime) : PrimeMultiplicityBound A (fun _ => 1) := by
  intro p hp s hs
  apply card_le_one.mpr
  intro m hm n hn
  by_contra hmn
  have hc := hA (hs m hm).1 (hs n hn).1 hmn
  have hd := Nat.dvd_gcd (hs m hm).2 (hs n hn).2
  rw [hc.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

end LambertDigits.Indices.Coprime
