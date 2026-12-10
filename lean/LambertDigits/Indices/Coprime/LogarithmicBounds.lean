import LambertDigits.Indices.Coprime.RealBounds
import LambertDigits.Rates.MertensGlobal
import Mathlib.Data.Nat.Log

/-! # The logarithmic prime-multiplicity example

`rem:erdos257` also permits `K p ≤ p / log p`. The only analytic
input needed here is the existing global prime-counting bound. Grouping
primes by their natural binary logarithm gives a convergent square series.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Indices.Coprime

/-- Each binary prime block contributes at most an explicit reciprocal square. -/
theorem prime_log_block_sum_le (s : Finset ℕ) (k : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Nat.log 2 p = k) :
    (∑ p ∈ s, 1 / ((p : ℝ) * log p)) ≤
      (8 / (log 2) ^ 2) * (1 / (k : ℝ) ^ 2) := by
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  by_cases hk : k = 0
  · have hempty : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hpos := Nat.log_pos (by decide : 1 < 2) (hs p hp).1.two_le
      rw [(hs p hp).2, hk] at hpos
      omega
    simp [hempty, hk]
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hden : 0 < (2 : ℝ) ^ k * ((k : ℝ) * log 2) := by positivity
  have hterm (p : ℕ) (hp : p ∈ s) :
      1 / ((p : ℝ) * log p) ≤ 1 / ((2 : ℝ) ^ k * ((k : ℝ) * log 2)) := by
    have hpprime := (hs p hp).1
    have hlower : (2 : ℝ) ^ k ≤ p := by
      exact_mod_cast (hs p hp).2 ▸ Nat.pow_log_le_self 2 hpprime.ne_zero
    have hlog : (k : ℝ) * log 2 ≤ log (p : ℝ) := by
      simpa only [Real.log_pow] using Real.log_le_log hpow hlower
    apply one_div_le_one_div_of_le hden
    exact mul_le_mul hlower hlog (by positivity) (by positivity)
  have hsubset : s ⊆ (2 ^ (k + 1)).primesLE := by
    intro p hp
    apply Nat.mem_primesLE.mpr
    refine ⟨?_, (hs p hp).1⟩
    have hupper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    rw [(hs p hp).2] at hupper
    exact hupper.le
  have hcount : (s.card : ℝ) ≤ 4 * (2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * log 2) := by
    have hupper : (1 : ℝ) < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
    have hpi := LambertDigits.Rates.primeCounting_le_four_div_log hupper
    have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by norm_cast
    rw [← hcast, Nat.floor_natCast] at hpi
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at hpi
    have hc : (s.card : ℝ) ≤ ((2 ^ (k + 1)).primesLE.card : ℝ) := by
      exact_mod_cast card_le_card hsubset
    rw [Nat.primesLE_card_eq_primeCounting] at hc
    exact hc.trans hpi
  have hcount' : (s.card : ℝ) ≤ 8 * (2 : ℝ) ^ k / ((k : ℝ) * log 2) := by
    calc
      _ ≤ 4 * (2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * log 2) := hcount
      _ ≤ 4 * (2 : ℝ) ^ (k + 1) / ((k : ℝ) * log 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ ∑ _p ∈ s, 1 / ((2 : ℝ) ^ k * ((k : ℝ) * log 2)) := sum_le_sum hterm
    _ = (s.card : ℝ) * (1 / ((2 : ℝ) ^ k * ((k : ℝ) * log 2))) := by simp
    _ ≤ (8 * (2 : ℝ) ^ k / ((k : ℝ) * log 2)) *
        (1 / ((2 : ℝ) ^ k * ((k : ℝ) * log 2))) :=
      mul_le_mul_of_nonneg_right hcount' (by positivity)
    _ = _ := by field_simp [hlog2.ne', hk0.ne', hpow.ne']

/-- The prime reciprocal-log series converges, by the existing prime-counting bound. -/
theorem prime_reciprocal_log_summable :
    Summable (fun p : ℕ => if p.Prime then 1 / ((p : ℝ) * log p) else 0) := by
  have hmajor : Summable (fun k : ℕ => (8 / (log 2) ^ 2) * (1 / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  apply summable_of_sum_le (c := ∑' k : ℕ, (8 / (log 2) ^ 2) * (1 / (k : ℝ) ^ 2))
  · intro p
    change 0 ≤ (if p.Prime then 1 / ((p : ℝ) * log p) else 0)
    split_ifs with hp
    · exact one_div_nonneg.mpr (mul_nonneg (by positivity)
        (log_nonneg (by exact_mod_cast hp.one_le)))
    · exact le_rfl
  · intro s
    let t := s.filter Nat.Prime
    calc
      _ = ∑ p ∈ t, 1 / ((p : ℝ) * log p) := by simp [t, sum_filter]
      _ = ∑ k ∈ t.image (Nat.log 2),
          ∑ p ∈ t.filter (fun p => Nat.log 2 p = k), 1 / ((p : ℝ) * log p) :=
        (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem (Nat.log 2) hp) _).symm
      _ ≤ ∑ k ∈ t.image (Nat.log 2), (8 / (log 2) ^ 2) * (1 / (k : ℝ) ^ 2) := by
        apply sum_le_sum
        intro k _
        apply prime_log_block_sum_le
        intro p hp
        exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
      _ ≤ _ := hmajor.sum_le_tsum _ (fun k _ => by positivity)

/-- The printed `p / log p` multiplicity majorant has a convergent square sum. -/
theorem logarithmic_prime_square_majorant_summable :
    Summable (fun p : ℕ => if p.Prime then ((p : ℝ) / log p) / (p : ℝ) ^ 2 else 0) := by
  apply prime_reciprocal_log_summable.congr
  intro p
  by_cases hp : p.Prime
  · simp only [if_pos hp]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hlog : log (p : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
    field_simp
  · simp [hp]

/-- Every real multiplicity bound dominated by the logarithmic example is admissible. -/
theorem real_prime_square_majorant_summable_of_log_bound
    {A : Set ℕ} {K : ℕ → ℝ} (hK : RealPrimeMultiplicityBound A K)
    (hlog : ∀ p : ℕ, p.Prime → K p ≤ (p : ℝ) / log p) :
    Summable (fun p : ℕ => if p.Prime then K p / (p : ℝ) ^ 2 else 0) := by
  apply logarithmic_prime_square_majorant_summable.of_nonneg_of_le
  · intro p
    split_ifs with hp
    · exact div_nonneg (realPrimeMultiplicityBound_nonneg hK hp) (sq_nonneg _)
    · exact le_rfl
  · intro p
    by_cases hp : p.Prime
    · simp only [if_pos hp]
      exact div_le_div_of_nonneg_right (hlog p hp) (sq_nonneg _)
    · simp [hp]

#print axioms prime_log_block_sum_le
#print axioms prime_reciprocal_log_summable
#print axioms logarithmic_prime_square_majorant_summable
#print axioms real_prime_square_majorant_summable_of_log_bound

end LambertDigits.Indices.Coprime
