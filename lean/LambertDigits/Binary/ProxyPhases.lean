import LambertDigits.Binary.ProxyIdentity
import Mathlib.Data.Int.ModEq

/-!
# Exact lattice and phase equations for general proxy heights

These are deterministic identities for the actual integer-valued height and
subcell. They justify the phase support in the paper's Poisson intensities.
They do not assert convergence of counts to those intensities.
-/

namespace LambertDigits.Binary

theorem proxy_lattice_identity (r t n : ℕ) :
    (proxySubcell r t n : ℤ) - (r : ℤ) * proxyHeight r t n =
      (t : ℤ) * LambertDigits.Digits.Laws.omega n - (r : ℤ) * n := by
  have hdiv : (r : ℤ) * ((t * LambertDigits.Digits.Laws.omega n / r : ℕ) : ℤ) +
      ((t * LambertDigits.Digits.Laws.omega n % r : ℕ) : ℤ) = (t : ℤ) * LambertDigits.Digits.Laws.omega n := by
    exact_mod_cast Nat.div_add_mod (t * LambertDigits.Digits.Laws.omega n) r
  unfold proxySubcell proxyHeight
  linarith

theorem proxy_phase_actual (r t n : ℕ) :
    Int.ModEq (t : ℤ)
      ((proxySubcell r t n : ℤ) - (r : ℤ) * proxyHeight r t n)
      (-(r : ℤ) * n) := by
  rw [proxy_lattice_identity]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(LambertDigits.Digits.Laws.omega n : ℤ), ?_⟩
  ring

theorem phasePeriod_mul_dvd (r t : ℕ) : t ∣ r * phasePeriod r t := by
  refine ⟨r / Nat.gcd r t, ?_⟩
  unfold phasePeriod
  calc
    r * (t / Nat.gcd r t) =
        (Nat.gcd r t * (r / Nat.gcd r t)) * (t / Nat.gcd r t) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left r t)]
    _ = (Nat.gcd r t * (t / Nat.gcd r t)) * (r / Nat.gcd r t) := by ring
    _ = t * (r / Nat.gcd r t) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right r t)]

theorem phasePeriod_modEq_scaled {r t m n : ℕ}
    (h : Nat.ModEq (phasePeriod r t) m n) :
    Int.ModEq (t : ℤ) ((r : ℤ) * m) ((r : ℤ) * n) := by
  apply Int.modEq_iff_dvd.mpr
  have hbase : (t : ℤ) ∣ (r : ℤ) * (phasePeriod r t : ℤ) := by
    exact_mod_cast phasePeriod_mul_dvd r t
  have hdiff := Nat.modEq_iff_dvd.mp h
  have hh := hbase.trans (mul_dvd_mul_left (r : ℤ) hdiff)
  simpa only [mul_sub] using hh

/-- The literal support congruence in equation `eq:res-proxy-rates`. -/
theorem proxy_phase_congruence {r t m n ψ ξ : ℕ} {j : ℤ}
    (hheight : proxyHeight r t n = (m : ℤ) + j)
    (hphase : Nat.ModEq (phasePeriod r t) m ψ)
    (hsource : Nat.ModEq (phasePeriod r t) n ξ) :
    Int.ModEq (t : ℤ)
      ((proxySubcell r t n : ℤ) - (r : ℤ) * ((ψ : ℤ) + j))
      (-(r : ℤ) * ξ) := by
  have hpositions : Int.ModEq (t : ℤ)
      ((r : ℤ) * ((m : ℤ) + j)) ((r : ℤ) * ((ψ : ℤ) + j)) := by
    simpa only [mul_add] using
      (phasePeriod_modEq_scaled hphase).add (Int.ModEq.refl ((r : ℤ) * j))
  have hleft := (Int.ModEq.refl (proxySubcell r t n : ℤ)).sub hpositions.symm
  have hactual := proxy_phase_actual r t n
  rw [hheight] at hactual
  have hright : Int.ModEq (t : ℤ) (-(r : ℤ) * n) (-(r : ℤ) * ξ) := by
    simpa only [neg_mul] using (phasePeriod_modEq_scaled hsource).neg
  exact (hleft.trans hactual).trans hright

theorem proxy_phase_with_remainders {r t m n : ℕ} {j : ℤ}
    (hheight : proxyHeight r t n = (m : ℤ) + j) :
    Int.ModEq (t : ℤ)
      ((proxySubcell r t n : ℤ) -
        (r : ℤ) * (((m % phasePeriod r t : ℕ) : ℤ) + j))
      (-(r : ℤ) * ((n % phasePeriod r t : ℕ) : ℤ)) := by
  apply proxy_phase_congruence hheight
  · simp [Nat.ModEq]
  · simp [Nat.ModEq]

@[simp] theorem phasePeriod_one (t : ℕ) : phasePeriod 1 t = t := by simp [phasePeriod]

@[simp] theorem proxySubcell_one (t n : ℕ) : proxySubcell 1 t n = 0 :=
  Nat.mod_one _

theorem proxyHeight_one_same_residue (t n : ℕ) :
    Int.ModEq (t : ℤ) (proxyHeight 1 t n) (n : ℤ) := by
  have hh := (proxy_phase_actual 1 t n).neg
  simpa using hh

#print axioms proxy_lattice_identity
#print axioms proxy_phase_congruence
#print axioms proxy_phase_with_remainders
#print axioms proxyHeight_one_same_residue

end LambertDigits.Binary
