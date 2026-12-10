import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Exact arithmetic characterization of an unshared site

All interval conditions are written without division: `D < 2*d ≤ 2*D`.
The roughness condition is deliberately absent from the deterministic
lemma; it is only needed later to estimate the probability of a witness.
-/

namespace LambertDigits.Digits.Foundation.Pivot

def InOctave (D d : ℕ) : Prop := D < 2 * d ∧ d ≤ D

def IsUnshared (D d x : ℕ) : Prop :=
  ∀ d' : ℕ, InOctave D d' → d' ≠ d → ¬ d' ∣ d * x

def HasSharedWitness (D d x : ℕ) : Prop :=
  ∃ g b : ℕ, g ∣ d ∧ b ∣ x ∧ 1 < b ∧ Nat.Coprime b (d / g) ∧
    D < 2 * (g * b) ∧ g * b ≤ D

lemma shared_witness_of_divides {D d d' x : ℕ}
    (hd : InOctave D d) (hd' : InOctave D d') (hne : d' ≠ d)
    (hshared : d' ∣ d * x) : HasSharedWitness D d x := by
  have hdpos : 0 < d := by obtain ⟨h, _⟩ := hd; omega
  have hd'pos : 0 < d' := by obtain ⟨h, _⟩ := hd'; omega
  let g := Nat.gcd d d'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d' hdpos
  have hgd : g ∣ d := Nat.gcd_dvd_left d d'
  have hgd' : g ∣ d' := Nat.gcd_dvd_right d d'
  have hmul : g * (d / g) = d := Nat.mul_div_cancel' hgd
  have hmul' : g * (d' / g) = d' := Nat.mul_div_cancel' hgd'
  have hcop : Nat.Coprime (d' / g) (d / g) :=
    (Nat.coprime_div_gcd_div_gcd hgpos).symm
  have hdiv : d' / g ∣ (d / g) * x := by
    obtain ⟨k, hk⟩ := hshared
    refine ⟨k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      g * ((d / g) * x) = d * x := by rw [← Nat.mul_assoc, hmul]
      _ = d' * k := hk
      _ = g * ((d' / g) * k) := by rw [← Nat.mul_assoc, hmul']
  have hbx : d' / g ∣ x := hcop.dvd_of_dvd_mul_left hdiv
  have hbpos : 0 < d' / g := Nat.div_pos (Nat.le_of_dvd hd'pos hgd') hgpos
  have hbne : d' / g ≠ 1 := by
    intro hb
    have heq : g = d' := by simpa only [hb, Nat.mul_one] using hmul'
    have hdd : d' ∣ d := heq ▸ hgd
    obtain ⟨k, hk⟩ := hdd
    have hk2 : 2 ≤ k := by
      by_contra hh
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · simp at hk
        omega
      · simp only [Nat.mul_one] at hk
        exact hne hk.symm
    have hle : 2 * d' ≤ d := by
      rw [hk, Nat.mul_comm 2 d']
      exact Nat.mul_le_mul_left d' hk2
    exact (not_lt_of_ge hd.2) (hd'.1.trans_le hle)
  refine ⟨g, d' / g, hgd, hbx, lt_of_le_of_ne hbpos (Ne.symm hbne), hcop, ?_, ?_⟩
  · simpa only [hmul'] using hd'.1
  · simpa only [hmul'] using hd'.2

lemma shared_divisor_of_witness {D d x : ℕ} (hd : InOctave D d)
    (hw : HasSharedWitness D d x) :
    ∃ d' : ℕ, InOctave D d' ∧ d' ≠ d ∧ d' ∣ d * x := by
  obtain ⟨g, b, hgd, hbx, hb, hcop, hlo, hhi⟩ := hw
  have hdpos : 0 < d := by obtain ⟨h, _⟩ := hd; omega
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgd hdpos
  have hne : g * b ≠ d := by
    intro heq
    have hdiv : d / g = b := by rw [← heq, Nat.mul_div_cancel_left b hgpos]
    rw [hdiv] at hcop
    have hb1 : b = 1 := by simpa using hcop.gcd_eq_one
    omega
  exact ⟨g * b, ⟨hlo, hhi⟩, hne, Nat.mul_dvd_mul hgd hbx⟩

/-- The exact deterministic content of the note's unshared-site lemma. -/
theorem unshared_iff_no_shared_witness {D d x : ℕ} (hd : InOctave D d) :
    IsUnshared D d x ↔ ¬ HasSharedWitness D d x := by
  constructor
  · intro hu hw
    obtain ⟨d', hd', hne, hdiv⟩ := shared_divisor_of_witness hd hw
    exact hu d' hd' hne hdiv
  · intro hn d' hd' hne hdiv
    exact hn (shared_witness_of_divides hd hd' hne hdiv)

theorem unshared_of_no_shared_witness {D d x : ℕ} (hd : InOctave D d)
    (hw : ¬ HasSharedWitness D d x) : IsUnshared D d x :=
  (unshared_iff_no_shared_witness hd).2 hw

/-- Releasing the prime 2 from roughness can leave a genuinely shared site. -/
theorem released_prime_two_counterexample : ¬ IsUnshared 15 15 2 := by
  intro h
  exact h 10 (by norm_num [InOctave]) (by decide) (by norm_num)

end LambertDigits.Digits.Foundation.Pivot
