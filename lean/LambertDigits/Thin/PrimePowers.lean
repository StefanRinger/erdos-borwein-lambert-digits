import LambertDigits.Thin.Assumptions
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Corollary from the slice lemma

Local Möbius inversion is applied on the divisor-closed set of divisors
of `a`. On this set, the function
`b ↦ if b.factorization p = v then c b else 0` is the slice under study.
This is the same inversion as in the paper, without additional quotient
indices.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

/-- Local Möbius inversion: vanishing of all partial sums associated
with the top `p`-slice forces the last coefficient to vanish. -/
theorem coefficient_eq_zero_of_slices {c : ℕ → ℤ} {a p v : ℕ}
    (ha : 0 < a) (hav : a.factorization p = v)
    (hs : ∀ m : ℕ, 0 < m → m ∣ a → m.factorization p = v → sliceSum c p v m = 0) :
    c a = 0 := by
  let f : ℕ → ℤ := fun b => if b.factorization p = v then c b else 0
  have hsum : ∀ n > 0, n ∈ {d : ℕ | d ∣ a} → (∑ b ∈ n.divisors, f b) = 0 := by
    intro n hn hna
    have hnfac : n.factorization p ≤ v := by
      rw [← hav]
      exact (Nat.factorization_le_iff_dvd hn.ne' ha.ne').mpr hna p
    by_cases hnv : n.factorization p = v
    · simpa only [sliceSum, Finset.sum_filter, f] using hs n hn hna hnv
    · apply Finset.sum_eq_zero
      intro b hb
      have hb0 : 0 < b := Nat.pos_of_mem_divisors hb
      have hbn : b ∣ n := Nat.dvd_of_mem_divisors hb
      have hbfac : b.factorization p ≤ n.factorization p :=
        (Nat.factorization_le_iff_dvd hb0.ne' hn.ne').mpr hbn p
      have hbne : b.factorization p ≠ v := by omega
      simp only [f, if_neg hbne]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := f) (g := fun _ => (0 : ℤ)) {d : ℕ | d ∣ a}
    (fun m n hmn hna => dvd_trans hmn hna)).mp hsum
  have hlast := hinv a ha (dvd_refl a)
  simpa only [mul_zero, Finset.sum_const_zero, f, hav, if_true] using hlast.symm

/-- Corollary with the literal constant 65, under the precisely
named slice statement of Lemma. The scales and final threshold are real.
-/
theorem thin_primepowers_of_slice_vanishing {B q : ℕ} {c : ℕ → ℤ}
    (hB : 2 ≤ B) (hslice : SliceVanishing B q c) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ a : ℕ, A₀ ≤ (a : ℝ) → c a ≠ 0 →
      ∀ p v : ℕ, p.Prime → 1 ≤ v → a.factorization p = v →
        ((p ^ v : ℕ) : ℝ) ≤ 65 * Real.logb B a := by
  let eta : ℝ := ∑' a : ℕ, |(c a : ℝ)| / a
  have heta : 0 ≤ eta := tsum_nonneg (fun a => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  obtain ⟨Y₀, hY₀1, hY₀⟩ := hslice
  obtain ⟨Y₁, hY₁1, hY₁⟩ := sliceWindowLength_eventually_le_65_log hB q heta
  refine ⟨max Y₀ Y₁, hY₀1.trans (le_max_left _ _), ?_⟩
  intro a ha hca p v hp hv hav
  have haY₀ : Y₀ ≤ (a : ℝ) := (le_max_left _ _).trans ha
  have haY₁ : Y₁ ≤ (a : ℝ) := (le_max_right _ _).trans ha
  have ha1 : 1 ≤ a := by exact_mod_cast hY₀1.trans haY₀
  have hap : 0 < a := by omega
  have hsmall : p ^ v < 32 * sliceWindowLength B q eta a := by
    by_contra h
    have hge : 32 * sliceWindowLength B q eta a ≤ p ^ v := Nat.le_of_not_gt h
    apply hca
    apply coefficient_eq_zero_of_slices hap hav
    intro m hm hma hmv
    have hm1 : 1 ≤ m := by omega
    have hma' : (m : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hap hma
    exact hY₀ a haY₀ m p v hm1 hma' hp hv hmv hge
  have hcast : ((p ^ v : ℕ) : ℝ) <
      32 * (sliceWindowLength B q eta a : ℝ) := by exact_mod_cast hsmall
  exact hcast.le.trans (hY₁ a haY₁)

/-- The prime-divisor conclusion of Corollary needed for Rankin's estimate.
-/
theorem thin_prime_divisors_of_slice_vanishing {B q : ℕ} {c : ℕ → ℤ}
    (hB : 2 ≤ B) (hslice : SliceVanishing B q c) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ a : ℕ, A₀ ≤ (a : ℝ) → c a ≠ 0 →
      ∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ 65 * Real.logb B a := by
  obtain ⟨A₀, hA₀, h⟩ := thin_primepowers_of_slice_vanishing hB hslice
  refine ⟨A₀, hA₀, ?_⟩
  intro a ha hca p hp hpa
  have ha1 : 1 ≤ a := by exact_mod_cast hA₀.trans ha
  have ha0 : a ≠ 0 := by omega
  have hv : 0 < a.factorization p := hp.factorization_pos_of_dvd ha0 hpa
  have hpow : p ≤ p ^ a.factorization p := le_self_pow hp.one_le hv.ne'
  exact (Nat.cast_le.mpr hpow).trans (h a ha hca p (a.factorization p) hp hv rfl)

#print axioms coefficient_eq_zero_of_slices
#print axioms thin_primepowers_of_slice_vanishing
#print axioms thin_prime_divisors_of_slice_vanishing

end LambertDigits.Thin
