import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.GoodTupleProbability

/-!
# A good exact-core tuple forces a genuine carry

The bridge uses the actual exponent `f (n+j)`.  For every allowed core it
checks the exact target equation `small j + card d + R = 2*j` and the
arithmetic decomposition on the regular sample.  No carry event is assumed.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def finiteCarryFree (f : ℕ → ℕ) (n : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, if f (n + j) < 2 * j then (2 : ℝ) ^ f (n + j) / (4 : ℝ) ^ j else 0

theorem binary_term_lower {v j R : ℕ} (h : 2 * j ≤ v + R) :
    (1 : ℝ) / (2 : ℝ) ^ R ≤ (2 : ℝ) ^ v / (4 : ℝ) ^ j := by
  have hp : (2 : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (v + R) :=
    pow_le_pow_right₀ (by norm_num) h
  have hbase : (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j := by rw [pow_mul]; norm_num
  rw [hbase, pow_add] at hp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [one_mul] using hp

theorem good_coordinate_card (u : Finset ℕ) (F : ℕ → ℕ) (R : ℕ) (q : ℝ)
    (hbad : (badCoordinateCount u F R : ℝ) ≤ q * u.card) :
    (1 - q) * u.card ≤ ((u.filter (fun i => F i < R)).card : ℝ) := by
  have hsplit := card_filter_add_card_filter_not (s := u) (p := fun i => R ≤ F i)
  simp only [not_le] at hsplit
  have hs : (badCoordinateCount u F R : ℝ) + (u.filter (fun i => F i < R)).card = u.card := by
    exact_mod_cast hsplit
  nlinarith

namespace ArithmeticSieveData

theorem goodTupleNumber_ne_zero_iff (D : ArithmeticSieveData) (M : ℕ)
    (F : ℕ → ℕ → ℕ) (R : ℕ) (q : ℝ) (n : ℕ) :
    D.goodTupleNumber M F R q n ≠ 0 ↔
      ∃ u ∈ D.shifts.powersetCard M, D.allHits n u ∧
        (badCoordinateCount u (F n) R : ℝ) ≤ q * M := by
  unfold goodTupleNumber
  rw [card_ne_zero]
  simp only [Finset.Nonempty, mem_filter]

theorem goodTuple_carry_lower (D : ArithmeticSieveData) (M : ℕ)
    (F : ℕ → ℕ → ℕ) (R : ℕ) (q : ℝ) (f small : ℕ → ℕ) (n : ℕ)
    (hgood : D.goodTupleNumber M F R q n ≠ 0)
    (hlevel : ∀ j ∈ D.shifts, ∀ d ∈ D.family j, small j + d.card + R = 2 * j)
    (hsplit : ∀ j ∈ D.shifts, ∀ d ∈ D.family j, D.core n j = some d →
      f (n + j) = small j + d.card + F n j) :
    (1 - q) * M / (2 : ℝ) ^ R ≤ finiteCarryFree f n D.shifts := by
  obtain ⟨u, hu, hall, hbad⟩ := (D.goodTupleNumber_ne_zero_iff M F R q n).mp hgood
  have hus := (mem_powersetCard.mp hu).1
  have hcard := (mem_powersetCard.mp hu).2
  have hcount := good_coordinate_card u (F n) R q (by simpa only [hcard] using hbad)
  rw [hcard] at hcount
  have hterm (j : ℕ) (hj : j ∈ u.filter (fun j => F n j < R)) :
      (1 : ℝ) / (2 : ℝ) ^ R ≤
        (if f (n + j) < 2 * j then (2 : ℝ) ^ f (n + j) / (4 : ℝ) ^ j else 0) := by
    rcases mem_filter.mp hj with ⟨hju, hjF⟩
    obtain ⟨d, hd, hcore⟩ := hall j hju
    have hl := hlevel j (hus hju) d hd
    have hs := hsplit j (hus hju) d hd hcore
    have hlt : f (n + j) < 2 * j := by omega
    rw [if_pos hlt]
    exact binary_term_lower (by omega)
  calc
    (1 - q) * M / (2 : ℝ) ^ R ≤
        ((u.filter (fun j => F n j < R)).card : ℝ) / (2 : ℝ) ^ R :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = ∑ _j ∈ u.filter (fun j => F n j < R), (1 : ℝ) / (2 : ℝ) ^ R := by
      rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ j ∈ u.filter (fun j => F n j < R),
        if f (n + j) < 2 * j then (2 : ℝ) ^ f (n + j) / (4 : ℝ) ^ j else 0 :=
      sum_le_sum hterm
    _ ≤ finiteCarryFree f n D.shifts := by
      unfold finiteCarryFree
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hus) (by
        intro j hj hnot
        split_ifs <;> positivity)

theorem goodTuple_forces_carry (D : ArithmeticSieveData) (M : ℕ)
    (F : ℕ → ℕ → ℕ) (R : ℕ) (q : ℝ) (f small : ℕ → ℕ) (n : ℕ)
    (hsize : (2 : ℝ) ^ R ≤ (1 - q) * M)
    (hgood : D.goodTupleNumber M F R q n ≠ 0)
    (hlevel : ∀ j ∈ D.shifts, ∀ d ∈ D.family j, small j + d.card + R = 2 * j)
    (hsplit : ∀ j ∈ D.shifts, ∀ d ∈ D.family j, D.core n j = some d →
      f (n + j) = small j + d.card + F n j) :
    1 ≤ finiteCarryFree f n D.shifts := by
  have h := D.goodTuple_carry_lower M F R q f small n hgood hlevel hsplit
  have h1 : (1 : ℝ) ≤ (1 - q) * M / (2 : ℝ) ^ R :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hsize)
  exact h1.trans h

end ArithmeticSieveData

end LambertDigits.Digits.Foundation.Resonant
