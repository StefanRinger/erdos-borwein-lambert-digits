import LambertDigits.Foundations.Analytic.PaperGlobalEvent
import LambertDigits.NumberFields.Galois.ResonanceSourceDecomposition

/-! # Exact multiplicity counts outside the printed middle window -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:res-capped-decomposition (Equation C.10), monotonicity
of the actual outside multiplicity count under inclusion of prime sets. -/
theorem omegaInMonotone {A B : Set ℕ} (hAB : A ⊆ B) (m : ℕ) :
    OmegaIn A m ≤ OmegaIn B m := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, hAB (mem_filter.mp hp).2⟩
  · intro p hp hnot
    exact Nat.zero_le _

/-- Paper: eq:res-capped-decomposition (Equation C.10), the small
multiplicity sum includes zero terms for primes absent from the source. -/
theorem smallValuationSumEqOmega (P m : ℕ) :
    (∑ p ∈ P.primesLE, m.factorization p) = OmegaIn {p | p ≤ P} m := by
  unfold OmegaIn
  symm
  apply sum_subset
  · intro p hp
    have hh : p ∈ m.primeFactors ∧ p ≤ P := by
      simpa only [mem_filter, Set.mem_setOf_eq] using hp
    exact Nat.mem_primesLE.mpr ⟨hh.2, Nat.prime_of_mem_primeFactors hh.1⟩
  · intro p hp hnot
    by_cases hm : m = 0
    · simp [hm]
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hdiv
      apply hnot
      simp only [mem_filter, Set.mem_setOf_eq]
      exact ⟨(Nat.prime_of_mem_primesLE hp).mem_primeFactors hdiv hm,
        (Nat.mem_primesLE.mp hp).1⟩

/-- Paper: eq:res-capped-decomposition (Equation C.10), above T the
actual Omega count equals the prime-factor count on the printed
prime-square-free event; no distinct-factor count is silently substituted. -/
theorem upperActiveOmegaEqCard (P₀ : Set ℕ) {P m : ℕ} {U : ℝ}
    (hm : m ≠ 0) (hPU : (P : ℝ) ≤ U)
    (hsquare : ∀ p : ℕ, p.Prime → P < p → ¬ p ^ 2 ∣ m) :
    OmegaIn {p | p ∈ P₀ ∧ U < (p : ℝ)} m =
      (m.primeFactors.filter (fun p => p ∈ P₀ ∧ U < (p : ℝ))).card := by
  simp only [OmegaIn, Finset.card_eq_sum_ones, Finset.sum_filter, Set.mem_setOf_eq]
  apply sum_congr rfl
  intro p hp
  split_ifs with h
  · have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hPp : P < p := by exact_mod_cast hPU.trans_lt h.2
    have hpos := hpprime.factorization_pos_of_dvd hm hpdvd
    have hlt : m.factorization p < 2 := by
      by_contra! hge
      exact hsquare p hpprime hPp ((hpprime.pow_dvd_iff_le_factorization hm).mpr hge)
    omega
  · rfl

/-- Paper: eq:res-capped-decomposition (Equation C.10), the literal
good event separately controls all small valuations and active upper
valuations by the same printed cap w. -/
theorem paperSourceGoodValuationBounds {X u : ℝ} {m : ℕ}
    (hg : paperSourceGood X u m) (P₀ : Set ℕ) :
    (∑ p ∈ (P X).primesLE, m.factorization p) ≤ w X ∧
      OmegaIn {p | p ∈ P₀ ∧ meanBound X u < (p : ℝ)} m ≤ w X := by
  constructor
  · rw [smallValuationSumEqOmega]
    exact (omegaInMonotone (fun p hp => Or.inl hp) m).trans hg.2.2
  · exact (omegaInMonotone (fun p hp => Or.inr hp.2) m).trans hg.2.2

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.omegaInMonotone
#print axioms LambertDigits.Foundations.Analytic.smallValuationSumEqOmega
#print axioms LambertDigits.Foundations.Analytic.upperActiveOmegaEqCard
#print axioms LambertDigits.Foundations.Analytic.paperSourceGoodValuationBounds
