/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.RandomCompletion

/-! # Deterministic local power completion of the good factor
-/

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

noncomputable def powerLocal (g : ℕ → ℂ) (P : Finset ℕ) (p k : ℕ) : ℂ :=
  if p ∈ P then g p ^ k else g (p ^ k)

noncomputable def powerCompletion (g : ℕ → ℂ) (P : Finset ℕ) : ℕ → ℂ :=
  fromPrimePowers (powerLocal g P)

@[simp] theorem powerLocal_zero (g : ℕ → ℂ) (hg1 : g 1 = 1)
    (P : Finset ℕ) (p : ℕ) : powerLocal g P p 0 = 1 := by
  simp [powerLocal, hg1]

theorem powerCompletion_multiplicative (g : ℕ → ℂ) (P : Finset ℕ) :
    Multiplicative (powerCompletion g P) := fromPrimePowers_multiplicative _

@[simp] theorem powerCompletion_one (g : ℕ → ℂ) (P : Finset ℕ) :
    powerCompletion g P 1 = 1 := fromPrimePowers_one _

theorem powerCompletion_oneBounded (g : ℕ → ℂ) (hg : OneBounded g)
    (P : Finset ℕ) : OneBounded (powerCompletion g P) := by
  apply fromPrimePowers_oneBounded
  intro p k hp hk
  unfold powerLocal
  split_ifs
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hg p hp.pos)
  · exact hg _ (pow_pos hp.pos k)

theorem powerCompletion_norm_le_one (g : ℕ → ℂ) (hg : OneBounded g)
    (P : Finset ℕ) (n : ℕ) : ‖powerCompletion g P n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [powerCompletion, fromPrimePowers]
  · exact powerCompletion_oneBounded g hg P n (Nat.pos_of_ne_zero hn)

/-- All prime values are preserved, including those inside P. -/
theorem powerCompletion_prime (g : ℕ → ℂ) (P : Finset ℕ)
    {p : ℕ} (hp : p.Prime) : powerCompletion g P p = g p := by
  simp [powerCompletion, fromPrimePowers_prime _ hp, powerLocal]

theorem powerCompletion_prime_power (g : ℕ → ℂ) (hg1 : g 1 = 1)
    (P : Finset ℕ) {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) (k : ℕ) :
    powerCompletion g P (p ^ k) = powerCompletion g P p ^ k := by
  rw [powerCompletion_prime g P hp, powerCompletion,
    fromPrimePowers_prime_pow _ (powerLocal_zero g hg1 P) hp]
  simp [powerLocal, hpP]

theorem powerCompletion_eq_of_exponents_le_one (g : ℕ → ℂ)
    (hgm : Multiplicative g) (hg1 : g 1 = 1) (P : Finset ℕ)
    {n : ℕ} (hn : 0 < n) (hsquarefree : ∀ p ∈ P, n.factorization p ≤ 1) :
    powerCompletion g P n = g n := by
  rw [← fromPrimePowers_reconstruct g hgm hg1 hn]
  unfold powerCompletion fromPrimePowers Finsupp.prod
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p ∈ P
  · have hk := hsquarefree p hp
    interval_cases he : n.factorization p <;> simp [powerLocal, hp, he, hg1]
  · simp [powerLocal, hp]

theorem powerCompletion_eq (g : ℕ → ℂ)
    (hgm : Multiplicative g) (hg1 : g 1 = 1) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {n : ℕ} (hn : 0 < n)
    (hsquarefree : ∀ p ∈ P, ¬p ^ 2 ∣ n) : powerCompletion g P n = g n := by
  apply powerCompletion_eq_of_exponents_le_one g hgm hg1 P hn
  intro p hp
  have hnot := hsquarefree p hp
  rw [(hP p hp).pow_dvd_iff_le_factorization hn.ne'] at hnot
  omega

end LambertDigits.Correlation.Construction
