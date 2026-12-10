import LambertDigits.Primes.ShortSums.SingularConditioning
import LambertDigits.Primes.ShortSums.ResidueClassesConditioning
import LambertDigits.Primes.ShortSums.PrimeScaling
import LambertDigits.Primes.ShortSums.VMVTClosure

/-!
# Classical Vinogradov conditioning

The recursion contract is assembled from the established
finite, algebraic, and analytic kernels.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

/-- The classical one-step theorem, without a remaining moment assumption. -/
theorem classical_moment_recursion : classicalMomentRecursion := by
  obtain ⟨C, hC, hfamily⟩ := exists_primeFamily_rootScale
  refine ⟨C, hC, ?_⟩
  intro k r N hk hr _hrmax hN
  obtain ⟨P, hcard, hP⟩ := hfamily k N hk hN
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN1 : 1 ≤ N := by exact_mod_cast hN0
  have hs : 1 ≤ (r - 1) * k := Nat.one_le_iff_ne_zero.mpr (by
    exact mul_ne_zero (by omega) (by omega))
  have hb : k + (r - 1) * k = r * k := by
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    calc
      k + (r - 1) * k = (r - 1 + 1) * k := by ring
      _ = r * k := by rw [hr1]
  rcases moment_conditioning_dichotomy_sharp hk hN1
    (Nat.le_add_right k ((r - 1) * k)) P hcard
    (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.2.1) with
      hsing | ⟨p, hp, hgood⟩
  · left
    simpa only [hb] using hsing
  · right
    obtain ⟨hprime, hkp, hNp, hroot, hupper⟩ := hP p hp
    refine ⟨p, hprime, hkp, hroot, hupper, ?_⟩
    have hstep := modulus_good_moment_energy_le hprime hkp hNp.le hs
    have hfinal := hgood.trans (mul_le_mul_of_nonneg_left hstep
      (show (0 : ℝ) ≤ 4 * (k : ℝ) ^ (6 : ℕ) by positivity))
    simpa only [hb, mul_assoc] using hfinal

#print axioms classical_moment_recursion

/-- The mean value theorem with uniform degree loss required on
the Vinogradov--Korobov route; no open mean-value or conditioning assumption. -/
theorem vinogradov_mean : vinogradovMean :=
  vinogradov_mean_of_recursion classical_moment_recursion

#print axioms vinogradov_mean

end LambertDigits.Primes.ShortSums
