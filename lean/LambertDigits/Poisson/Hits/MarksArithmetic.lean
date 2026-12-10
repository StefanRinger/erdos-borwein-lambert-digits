import LambertDigits.Poisson.Hits.MarksDecomposition
import LambertDigits.Arithmetic.Model.ModulusBounds

/-!
# Exact τ arithmetic on the global comparison event

No saturation in the small part and no squares above P mean that
the remainder after taking the gcd is squarefree and coprime to the
small part. This gives exact agreement of the exponent and mark with
the truncated array, before probability errors are introduced.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits

/-- The remainder after the small gcd carries exactly the large valuations. -/
theorem largeRest_factorization {Q n P : ℕ} (hQ : Q ≠ 0) (hn : n ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ P → n.factorization p ≤ Q.factorization p)
    (p : ℕ) :
    (n / Nat.gcd Q n).factorization p = if p ≤ P then 0 else n.factorization p := by
  rw [Nat.factorization_div (Nat.gcd_dvd_right Q n),
    Nat.factorization_gcd hQ hn, Finsupp.tsub_apply, Finsupp.inf_apply]
  by_cases hp : p.Prime
  · by_cases hpP : p ≤ P
    · rw [if_pos hpP, min_eq_right (hsmall p hp hpP), Nat.sub_self]
    · have hpQ : ¬p ∣ Q := fun h => hpP (honly p hp h)
      rw [if_neg hpP, Nat.factorization_eq_zero_of_not_dvd hpQ, zero_min, Nat.sub_zero]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem largeRest_primeFactors {Q n P : ℕ} (hQ : Q ≠ 0) (hn : n ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ P → n.factorization p ≤ Q.factorization p) :
    (n / Nat.gcd Q n).primeFactors = LambertDigits.Arithmetic.Model.largePrimeFactors P n := by
  have hg : 0 < Nat.gcd Q n := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hQ)
  have hr : n / Nat.gcd Q n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.gcd_dvd_right Q n)) hg).ne'
  ext p
  constructor
  · intro hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hr (Nat.dvd_of_mem_primeFactors hp)
    have hpP : P < p := by
      rw [largeRest_factorization hQ hn honly hsmall p] at hpos
      split_ifs at hpos with h
      · omega
      · omega
    exact mem_filter.mpr ⟨Nat.primeFactors_mono
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right Q n)) hn hp, hpP⟩
  · intro hp
    obtain ⟨hpn, hpP⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpn)
    have hrpos : 0 < (n / Nat.gcd Q n).factorization p := by
      rw [largeRest_factorization hQ hn honly hsmall p, if_neg (by omega)]
      exact hpos
    exact hprime.mem_primeFactors (Nat.dvd_of_factorization_pos hrpos.ne') hr

theorem smallPart_coprime_largeRest {Q n P : ℕ} (hQ : Q ≠ 0) (hn : n ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ P → n.factorization p ≤ Q.factorization p) :
    (Nat.gcd Q n).Coprime (n / Nat.gcd Q n) := by
  have hg : 0 < Nat.gcd Q n := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hQ)
  have hr : n / Nat.gcd Q n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.gcd_dvd_right Q n)) hg).ne'
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.factorization_inj (Nat.gcd_ne_zero_left hg.ne') (by decide : (1 : ℕ) ≠ 0)
  rw [Nat.factorization_gcd hg.ne' hr]
  ext p
  simp only [Finsupp.inf_apply, Nat.factorization_one, Finsupp.zero_apply]
  by_cases hpP : p ≤ P
  · rw [largeRest_factorization hQ hn honly hsmall p, if_pos hpP, _root_.min_zero]
  · have hQg : (Nat.gcd Q n).factorization p = 0 := by
      by_cases hp : p.Prime
      · have hpQ : ¬p ∣ Q := fun h => hpP (honly p hp h)
        rw [Nat.factorization_gcd hQ hn, Finsupp.inf_apply,
          Nat.factorization_eq_zero_of_not_dvd hpQ, zero_min]
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
    rw [hQg, zero_min]

theorem largeRest_squarefree {Q n P : ℕ} (hQ : Q ≠ 0) (hn : n ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ P → n.factorization p ≤ Q.factorization p)
    (hlarge : ∀ p : ℕ, p.Prime → P < p → ¬p ^ 2 ∣ n) :
    Squarefree (n / Nat.gcd Q n) := by
  have hg : 0 < Nat.gcd Q n := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hQ)
  have hr : n / Nat.gcd Q n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.gcd_dvd_right Q n)) hg).ne'
  apply (Nat.squarefree_iff_factorization_le_one hr).mpr
  intro p
  rw [largeRest_factorization hQ hn honly hsmall p]
  split_ifs with hpP
  · omega
  · by_cases hp : p.Prime
    · have hnot : ¬2 ≤ n.factorization p := by
        intro h
        exact hlarge p hp (by omega) ((hp.pow_dvd_iff_le_factorization hn).mpr h)
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The entire decomposition of exponent and mark at the small gcd. -/
theorem tau_gcd_split {Q n P : ℕ} (hQ : Q ≠ 0) (hn : n ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ P → n.factorization p ≤ Q.factorization p)
    (hlarge : ∀ p : ℕ, p.Prime → P < p → ¬p ^ 2 ∣ n) :
    LambertDigits.Digits.Laws.vTau n = LambertDigits.Digits.Laws.vTau (Nat.gcd Q n) +
      (LambertDigits.Arithmetic.Model.largePrimeFactors P n).card ∧
    LambertDigits.Digits.Laws.markU n = LambertDigits.Digits.Laws.markU (Nat.gcd Q n) := by
  have hg : 0 < Nat.gcd Q n := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hQ)
  have hr : n / Nat.gcd Q n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.gcd_dvd_right Q n)) hg).ne'
  have h := tau_smallPart_squarefreeRest hg.ne' hr
    (smallPart_coprime_largeRest hQ hn honly hsmall)
    (largeRest_squarefree hQ hn honly hsmall hlarge)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right Q n)] at h
  have hω : LambertDigits.Digits.Laws.omega (n / Nat.gcd Q n) =
      (LambertDigits.Arithmetic.Model.largePrimeFactors P n).card := by
    change LambertDigits.Arithmetic.Model.omega (n / Nat.gcd Q n) = _
    rw [LambertDigits.Arithmetic.Model.array_omega_eq_card, largeRest_primeFactors hQ hn honly hsmall]
  rwa [hω] at h

/-- Division by a small dilation preserves the exact τ decomposition. -/
theorem tau_div_gcd_split {Q n d P : ℕ} (hQ : Q ≠ 0) (hn : n ≠ 0)
    (hd : 0 < d) (hdQ : d ∣ Q) (hdn : d ∣ n) (hdP : d ≤ P)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ P → n.factorization p ≤ Q.factorization p)
    (hlarge : ∀ p : ℕ, p.Prime → P < p → ¬p ^ 2 ∣ n) :
    LambertDigits.Digits.Laws.vTau (n / d) = LambertDigits.Digits.Laws.vTau (Nat.gcd Q n / d) +
      (LambertDigits.Arithmetic.Model.largePrimeFactors P n).card ∧
    LambertDigits.Digits.Laws.markU (n / d) = LambertDigits.Digits.Laws.markU (Nat.gcd Q n / d) := by
  have hQd : Q / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) hdQ) hd).ne'
  have hnd : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hd).ne'
  have hsmall' : ∀ p : ℕ, p.Prime → p ≤ P →
      (n / d).factorization p ≤ (Q / d).factorization p := by
    intro p hp hpP
    simp only [Nat.factorization_div hdn, Nat.factorization_div hdQ, Finsupp.tsub_apply]
    exact Nat.sub_le_sub_right (hsmall p hp hpP) _
  have hlarge' : ∀ p : ℕ, p.Prime → P < p → ¬p ^ 2 ∣ n / d := by
    intro p hp hpP hdiv
    exact hlarge p hp hpP (hdiv.trans (Nat.div_dvd_of_dvd hdn))
  have h := tau_gcd_split hQd hnd
    (fun p hp hpQ => honly p hp (hpQ.trans (Nat.div_dvd_of_dvd hdQ)))
    hsmall' hlarge'
  rw [Nat.gcd_div hdQ hdn, LambertDigits.Arithmetic.Model.large_prime_factors_div hn hd hdn hdP] at h
  exact h

open LambertDigits.Arithmetic.Model.PaperParameter

/-- An unsaturated initial class contains all small valuations of the
actual source, not merely its prime support. -/
theorem smallValuations_le_modulus (Y : ℝ) (s : Fin (Q Y)) (n t : ℕ)
    (hnt : n + t ≠ 0) (hn : n % Q Y = s.val)
    (hsat : ∀ p ∈ (P Y).primesLE, ¬p ^ exponentQ Y p ∣ s.val + t) :
    ∀ p : ℕ, p.Prime → p ≤ P Y → (n + t).factorization p ≤ (Q Y).factorization p := by
  intro p hp hpP
  have hpMem := Nat.mem_primesLE.mpr ⟨hpP, hp⟩
  have hpowQ : p ^ exponentQ Y p ∣ Q Y := primePower_dvd_Q hpMem
  have hmod : Nat.ModEq (Q Y) n s.val := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt] using hn
  have hmodt := hmod.add_right t
  have hnot : ¬p ^ exponentQ Y p ∣ n + t := by
    intro h
    exact hsat p hpMem ((hmodt.dvd_iff hpowQ).mp h)
  have hlt : (n + t).factorization p < exponentQ Y p := by
    by_contra h
    exact hnot ((hp.pow_dvd_iff_le_factorization hnt).mpr (by omega))
  exact hlt.le.trans ((hp.pow_dvd_iff_le_factorization (Q_pos Y).ne').mp hpowQ)

/-- Exact landing data in the binary τ case: small initial data plus
middle and upper prime counts; the small part carries the mark. -/
theorem tau_decomposition (Y : ℝ) (s : Fin (Q Y)) (n t d : ℕ)
    (hnt : n + t ≠ 0) (hd : 0 < d) (hdQ : d ∣ Q Y)
    (hdnt : d ∣ n + t) (hdP : d ≤ P Y) (hn : n % Q Y = s.val)
    (hsat : ∀ p ∈ (P Y).primesLE, ¬p ^ exponentQ Y p ∣ s.val + t)
    (hlarge : ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + t)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y) :
    LambertDigits.Digits.Laws.vTau ((n + t) / d) = LambertDigits.Digits.Laws.vTau (smallPartial Y s t / d) +
      meanCount Y n t + remainderCount Y n t ∧
    LambertDigits.Digits.Laws.markU ((n + t) / d) = LambertDigits.Digits.Laws.markU (smallPartial Y s t / d) := by
  obtain ⟨hE, hU⟩ := tau_div_gcd_split (Q_pos Y).ne' hnt hd hdQ hdnt hdP
    (fun p hp hpQ => prime_dvd_Q_le_P Y hp hpQ)
    (smallValuations_le_modulus Y s n t hnt hn hsat) hlarge
  rw [small_partial_eq_sample Y s n t hn] at hE hU
  refine ⟨?_, hU⟩
  rw [LambertDigits.Arithmetic.Model.large_prime_factors_window hnt hPU] at hE
  simpa only [meanCount, meanPrimes, remainderCount,
    min_eq_right hrest, Nat.add_assoc] using hE

#print axioms tau_decomposition
#print axioms tau_div_gcd_split

end LambertDigits.Poisson.Hits
