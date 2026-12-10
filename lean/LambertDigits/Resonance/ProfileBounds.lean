import LambertDigits.Resonance.ProfileCounts
import LambertDigits.Resonance.ZeroBlocks.Coefficients
import Mathlib.Tactic.Ring

/-! # Passage from the prime sum to active mass -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.Normality.Divergence
open LambertDigits.Profiles.Adaptive
open LambertDigits.Resonance.ZeroBlocks

/-- A loss of a factor two in the exponent absorbs both the Mertens error
and the additive constant in the active scale. -/
theorem splitMassOfLogLog {Q : Set ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ x : ℝ in atTop,
      Real.log (Real.log x) ^ δ ≤ activePrimeReciprocalSum Q x ∧
      Real.log (Real.log x) ^ δ ≤ activePrimeReciprocalSum ({p : ℕ | p.Prime} \ Q) x) :
    SplitMass {p : ℕ | p.Prime} Q (δ / 2) := by
  obtain ⟨C, hC, hM⟩ := activeMertens_all_primes
  have hlim : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [h, hM, hlim.eventually_ge_atTop (C + 2)] with x hx hMx hlarge
  have hL : 2 ≤ Real.log (Real.log x) := by linarith
  have hupper : activeMass {p : ℕ | p.Prime} x ≤ Real.log (Real.log x) ^ (2 : ℕ) := by
    have hm := (abs_le.mp hMx).2
    unfold activeMass
    nlinarith
  have hm0 : 0 ≤ activeMass {p : ℕ | p.Prime} x :=
    le_trans (by norm_num) (activeMass_ge_two _ _)
  have hpow : activeMass {p : ℕ | p.Prime} x ^ (δ / 2) ≤ Real.log (Real.log x) ^ δ := by
    calc
      _ ≤ (Real.log (Real.log x) ^ (2 : ℕ)) ^ (δ / 2) :=
        Real.rpow_le_rpow hm0 hupper (by positivity)
      _ = _ := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by linarith : 0 ≤ Real.log (Real.log x)),
          show (2 : ℝ) * (δ / 2) = δ by ring]
  exact ⟨hpow.trans hx.1, hpow.trans hx.2⟩

end LambertDigits.Resonance.Lattice
