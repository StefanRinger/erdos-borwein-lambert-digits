import LambertDigits.Normality.Divergence.Exponential.Model
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CeilingAPOffsets

/-!
# Actual common read offsets for the divergent active-prime class

Only the finite read geometry and the prime-count multiplier identity are
used from the reading-sites and coefficient modules. No asymptotic or density premise is used.
-/

namespace LambertDigits.Normality.Divergence.Exponential

open Finset Filter LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.ZeroBlocks
open scoped Classical
noncomputable section

/-- Paper: F:structure, the full active-prime count
    is invariant under a multiplier coprime to every selected prime.
-/
theorem primeCountIn_mul_of_not_dvd (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (r n : ℕ)
    (hr : ∀ p ∈ P, ¬p ∣ r) :
    LambertDigits.Digits.Foundation.Resonant.primeCountIn P (r * n) =
      LambertDigits.Digits.Foundation.Resonant.primeCountIn P n := by
  unfold LambertDigits.Digits.Foundation.Resonant.primeCountIn
  congr 1
  apply Finset.filter_congr
  intro p hp
  exact (hP p hp).dvd_mul.trans (or_iff_right (hr p hp))

namespace ModelData
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

/-- Paper: F:structure, actual common read offset.
-/
theorem dilation_pos {Y : ℕ} (r : C.Dilation Y) : 0 < (r : ℕ) := by
  have h := (mem_Ioc.mp r.property).1
  omega

/-- Paper: F:structure, actual common read offset.
-/
theorem site_eq_ceilingSourceOffset (Y s : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y))) :
    (C.site Y s r j : ℕ) = ceilingSourceOffset (r : ℕ) s (j : ℕ) := by
  have hm := mul_ceilIndex_eq_residueOffset (C.dilation_pos r) (Nat.ModEq.refl s)
  have ho : ceilIndex (r : ℕ) s * (r : ℕ) - s =
      ceilingResidueOffset (r : ℕ) s := by
    rw [Nat.mul_comm] at hm
    omega
  rw [C.site_eq, ho]
  exact Nat.add_comm _ _

/-- Paper: F:structure, actual common read offset.
The true arithmetic point n, the stored offset, and the actual starting
position ceil(n/d) satisfy the exact same read equation.
-/
theorem actual_read_numerator (Y s n : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hdQ : (r : ℕ) ∣ C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    n + (C.site Y s r j : ℕ) =
      (r : ℕ) * (ceilIndex (r : ℕ) n + (j : ℕ)) := by
  rw [C.site_eq_ceilingSourceOffset]
  exact (ap_ceil_read_numerator (C.dilation_pos r) hdQ hn (j : ℕ)).symm

/-- Paper: F:structure, actual common read offset.
-/
theorem prime_dvd_actual_read_iff (Y s n p : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hDw : C.D Y ≤ C.w Y) (hp : p ∈ C.primes Y)
    (hdQ : (r : ℕ) ∣ C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    p ∣ ceilIndex (r : ℕ) n + (j : ℕ) ↔ p ∣ n + (C.site Y s r j : ℕ) := by
  have hp' := (mem_activePrimeWindow d.P₀ (C.w Y) p (C.z Y)).mp hp
  rw [C.site_eq_ceilingSourceOffset]
  exact large_prime_dvd_ceil_read_iff hp'.1 (C.dilation_pos r)
    (mem_Ioc.mp r.property).2 (hDw.trans_lt hp'.2.2.1) hdQ hn (j : ℕ)

/-- Paper: F:structure, actual common read offset.
The model count at the stored read offset is exactly the active-window
prime count of the coefficient argument, including repeated prime divisors.
-/
theorem counts_eq_actual_read (Y s n : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hDw : C.D Y ≤ C.w Y) (hdQ : (r : ℕ) ∣ C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    C.counts Y n (C.site Y s r j) =
      ((C.primes Y).filter (fun p => p ∣ ceilIndex (r : ℕ) n + (j : ℕ))).card := by
  unfold counts
  congr 1
  apply filter_congr
  intro p hp
  exact (C.prime_dvd_actual_read_iff Y s n p r j hDw hp hdQ hn).symm

/-- Paper: F:structure, actual common read offset.
-/
theorem counts_eq_actual_read_eventually {B : ℕ} (hframe : C.FrameConditions B) :
    ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
        C.counts Y n (C.site Y s r j) =
          ((C.primes Y).filter
            (fun p => p ∣ ceilIndex (r : ℕ) n + (j : ℕ))).card := by
  filter_upwards [hframe.dilation_dvd_modulus, hframe.small_dilations] with Y hQ hw
  intro s _ n hn r j
  exact C.counts_eq_actual_read Y s n r j hw (hQ r) hn

end ModelData
end
end LambertDigits.Normality.Divergence.Exponential
