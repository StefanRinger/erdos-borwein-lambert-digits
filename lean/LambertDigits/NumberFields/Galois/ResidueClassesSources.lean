import LambertDigits.Poisson.Hits.MarksInitial

/-! # The full source residue class is known before reading -/

noncomputable section
open Filter
open scoped Topology Classical

namespace LambertDigits.NumberFields.Galois

theorem quotient_residue_eq_of_modEq {Q L a N s : ℕ}
    (hQL : a * L ∣ Q) (hmod : Nat.ModEq Q N s) (i : ℕ) :
    ((N + i) / a) % L = ((s + i) / a) % L := by
  have h := (hmod.add_right i).of_dvd hQL
  change (N + i) % (a * L) = (s + i) % (a * L) at h
  have hh := congrArg (fun x : ℕ => x / a) h
  simpa only [Nat.mod_mul_right_div_self] using hh

theorem mul_period_dvd_of_quotient {Q a L : ℕ} (ha : a ∣ Q) (hL : L ∣ Q / a) :
    a * L ∣ Q := by
  simpa only [Nat.mul_div_cancel' ha] using Nat.mul_dvd_mul_left a hL

theorem full_source_residue_eventually (L : ℕ) (hL : 0 < L) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℕ, 0 < a → a ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y →
      a ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q Y →
      ∀ N s : ℕ, Nat.ModEq (LambertDigits.Arithmetic.Model.PaperParameter.Q Y) N s → ∀ i : ℕ,
        ((N + i) / a) % L = ((s + i) / a) % L := by
  filter_upwards [LambertDigits.Poisson.Hits.fixedPeriod_dvd_quotient_eventually L hL] with Y hY
  intro a ha haD haQ N s hmod i
  exact quotient_residue_eq_of_modEq
    (mul_period_dvd_of_quotient haQ (hY a ha haD)) hmod i

#print axioms quotient_residue_eq_of_modEq
#print axioms full_source_residue_eventually
end LambertDigits.NumberFields.Galois
