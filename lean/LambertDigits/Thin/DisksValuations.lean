import LambertDigits.Thin.Parameter

/-! # Valuation techniques and divisor windows for Lemma

The arguments use positive natural positions. Only the later sample
consists of integers; its positive elements are inserted using `Int.toNat`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- An increment divisible by p^s does not change the p-valuation
when p^s does not divide the original positive number. -/
theorem factorization_add_eq_of_not_dvd_pow {p s n k : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hk : p ^ s ∣ k) (hnp : ¬ p ^ s ∣ n) :
    (n + k).factorization p = n.factorization p := by
  have hnk : n + k ≠ 0 := by omega
  have hlt : n.factorization p < s := by
    by_contra h
    exact hnp ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega))
  have hk0 : p ^ n.factorization p ∣ k := (pow_dvd_pow p hlt.le).trans hk
  have hk1 : p ^ (n.factorization p + 1) ∣ k := (pow_dvd_pow p hlt).trans hk
  have hlo : n.factorization p ≤ (n + k).factorization p :=
    (hp.pow_dvd_iff_le_factorization hnk).mp (dvd_add (Nat.ordProj_dvd n p) hk0)
  have hhi : (n + k).factorization p < n.factorization p + 1 := by
    by_contra h
    have hd : p ^ (n.factorization p + 1) ∣ n + k :=
      (hp.pow_dvd_iff_le_factorization hnk).mpr (by omega)
    have hdn : p ^ (n.factorization p + 1) ∣ n := (Nat.dvd_add_iff_left hk1).mpr hd
    exact Nat.pow_succ_factorization_not_dvd hn.ne' hp hdn
  omega

/-- Equality of valuations under an increment divisible by p^s,
when neither number is divisible by the next power. -/
theorem factorization_add_eq_below_next_power {p s n k : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hk : p ^ s ∣ k)
    (hnp : ¬ p ^ (s + 1) ∣ n) (hnkp : ¬ p ^ (s + 1) ∣ n + k) :
    (n + k).factorization p = n.factorization p := by
  have hnk : n + k ≠ 0 := by omega
  have hnf : n.factorization p ≤ s := by
    by_contra h
    exact hnp ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega))
  have hnkf : (n + k).factorization p ≤ s := by
    by_contra h
    exact hnkp ((hp.pow_dvd_iff_le_factorization hnk).mpr (by omega))
  have hk0 : p ^ n.factorization p ∣ k := (pow_dvd_pow p hnf).trans hk
  have hk1 : p ^ (n + k).factorization p ∣ k := (pow_dvd_pow p hnkf).trans hk
  apply Nat.le_antisymm
  · exact (hp.pow_dvd_iff_le_factorization hn.ne').mp
      ((Nat.dvd_add_iff_left hk1).mpr (Nat.ordProj_dvd (n + k) p))
  · exact (hp.pow_dvd_iff_le_factorization hnk).mp
      (dvd_add (Nat.ordProj_dvd n p) hk0)

/-- Away from the distinguished index, a larger period divides no
second value in the same window. -/
theorem not_dvd_offcenter_window {w m i₀ I i : ℕ}
    (hm : w ∣ m) (hi₀m : i₀ ≤ m) (hi₀I : i₀ ≤ I)
    (hiI : i ≤ I) (hii₀ : i ≠ i₀) (hIw : I < w) :
    ¬ w ∣ m - i₀ + i := by
  intro hd
  by_cases hi : i₀ < i
  · have he : m - i₀ + i = m + (i - i₀) := by omega
    rw [he] at hd
    have hgap : w ∣ i - i₀ := (Nat.dvd_add_iff_right hm).mpr hd
    have hw : w ≤ i - i₀ := Nat.le_of_dvd (by omega) hgap
    omega
  · have hi' : i < i₀ := by omega
    have he : m = (m - i₀ + i) + (i₀ - i) := by omega
    rw [he] at hm
    have hgap : w ∣ i₀ - i := (Nat.dvd_add_iff_right hd).mpr hm
    have hw : w ≤ i₀ - i := Nat.le_of_dvd (by omega) hgap
    omega

/-- The distinguished exponent drops by exactly one when the increment
has valuation v−1 and the original value has valuation v. -/
theorem factorization_slice_center {p v m k : ℕ} (hp : p.Prime)
    (hv : 1 ≤ v) (hm : 0 < m) (hk : 0 < k)
    (hmv : m.factorization p = v) (hkv : k.factorization p = v - 1) :
    (m + k).factorization p = v - 1 := by
  have hpvm : p ^ v ∣ m := (hp.pow_dvd_iff_le_factorization hm.ne').mpr hmv.ge
  have hnot : ¬ p ^ v ∣ k := by
    intro hd
    have hle := (hp.pow_dvd_iff_le_factorization hk.ne').mp hd
    omega
  simpa only [Nat.add_comm k m, hkv] using
    factorization_add_eq_of_not_dvd_pow hp hk hpvm hnot

/-- Comparing factorizations requires only the prime factors of the divisor. -/
theorem dvd_of_factorization_le_on_prime_factors {a n n' : ℕ}
    (ha : a ≠ 0) (hn : n ≠ 0) (hn' : n' ≠ 0) (han : a ∣ n)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ a → n.factorization p ≤ n'.factorization p) :
    a ∣ n' := by
  apply (Nat.factorization_prime_le_iff_dvd ha hn').mp
  intro p hp
  by_cases hpa : p ∣ a
  · exact ((Nat.factorization_le_iff_dvd ha hn).mpr han p).trans (hfac p hp hpa)
  · rw [Nat.factorization_eq_zero_of_not_dvd hpa]
    exact Nat.zero_le _

/-- For small divisors, equal valuations at all small primes suffice. -/
theorem small_dvd_iff_of_factorization_eq {H a n n' : ℕ}
    (ha : a ≠ 0) (haH : a ≤ H) (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hfac : ∀ p : ℕ, p.Prime → p ≤ H → n.factorization p = n'.factorization p) :
    a ∣ n ↔ a ∣ n' := by
  constructor
  · intro hd
    apply dvd_of_factorization_le_on_prime_factors ha hn hn' hd
    intro p hp hpa
    exact (hfac p hp ((Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hpa).trans haH)).le
  · intro hd
    apply dvd_of_factorization_le_on_prime_factors ha hn' hn hd
    intro p hp hpa
    exact (hfac p hp ((Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hpa).trans haH)).ge

/-- Two finite sums agree when their nonzero terms have precisely
the same indices. -/
theorem sum_eq_sum_of_nonzero_mem_iff {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℤ)
    (h : ∀ a : α, f a ≠ 0 → (a ∈ s ↔ a ∈ t)) :
    (∑ a ∈ s, f a) = ∑ a ∈ t, f a := by
  have hs : (∑ a ∈ s, f a) = ∑ a ∈ s ∪ t, f a := by
    apply sum_subset subset_union_left
    intro a hau has
    by_contra hfa
    have hat : a ∈ t := (mem_union.mp hau).resolve_left has
    exact has ((h a hfa).mpr hat)
  have ht : (∑ a ∈ t, f a) = ∑ a ∈ s ∪ t, f a := by
    apply sum_subset subset_union_right
    intro a hau hat
    by_contra hfa
    have has : a ∈ s := (mem_union.mp hau).resolve_right hat
    exact hat ((h a hfa).mp has)
  exact hs.trans ht.symm

/-- The elementary support adapter for the full divisor coefficients. -/
theorem sum_divisors_eq_of_support_dvd_iff {c : ℕ → ℤ} {n n' : ℕ}
    (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : ∀ a : ℕ, c a ≠ 0 → (a ∣ n ↔ a ∣ n')) :
    (∑ a ∈ n.divisors, c a) = ∑ a ∈ n'.divisors, c a := by
  apply sum_eq_sum_of_nonzero_mem_iff
  intro a hca
  constructor
  · intro ha
    exact Nat.mem_divisors.mpr ⟨(h a hca).mp (Nat.dvd_of_mem_divisors ha), hn'⟩
  · intro ha
    exact Nat.mem_divisors.mpr ⟨(h a hca).mpr (Nat.dvd_of_mem_divisors ha), hn⟩

/-- If exactly the top p-slice is lost, the difference between the
divisor-coefficient sums is exactly Δ_p(n). -/
theorem sum_divisors_sub_eq_slice_of_support_dvd_iff {c : ℕ → ℤ} {n n' p v : ℕ}
    (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : ∀ a : ℕ, c a ≠ 0 → (a ∣ n' ↔ a ∣ n ∧ a.factorization p ≠ v)) :
    (∑ a ∈ n.divisors, c a) - (∑ a ∈ n'.divisors, c a) = sliceSum c p v n := by
  have hsum : (∑ a ∈ n'.divisors, c a) =
      ∑ a ∈ n.divisors.filter (fun a => a.factorization p ≠ v), c a := by
    apply sum_eq_sum_of_nonzero_mem_iff
    intro a hca
    constructor
    · intro ha
      obtain ⟨hd, hf⟩ := (h a hca).mp (Nat.dvd_of_mem_divisors ha)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, hf⟩
    · intro ha
      obtain ⟨hd, hf⟩ := mem_filter.mp ha
      exact Nat.mem_divisors.mpr ⟨(h a hca).mpr ⟨Nat.dvd_of_mem_divisors hd, hf⟩, hn'⟩
  rw [hsum]
  have hpart := sum_filter_add_sum_filter_not n.divisors
    (fun a => a.factorization p = v) c
  change _ = ∑ a ∈ n.divisors.filter (fun a => a.factorization p = v), c a
  linarith

end LambertDigits.Thin
