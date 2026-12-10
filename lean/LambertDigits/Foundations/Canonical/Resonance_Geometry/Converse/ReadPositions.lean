import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Model
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CeilingAPOffsets

/-! # The literal read offsets and coefficient arguments

The offset stored in `LambertDigits.Resonance.Geometry.Converse.ExponentialData` is identified with the actual
ceiling residue offset. Divisibility of the AP modulus by every dilation
then gives the physical read equation. Active primes above the dilation
cutoff count exactly the primes of the coefficient argument being read.
-/

namespace LambertDigits.Resonance.Geometry.Converse

open Finset Filter LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.ZeroBlocks
open scoped Classical
noncomputable section

namespace ExponentialData
variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

theorem dilation_pos {Y : ℕ} (r : C.Dilation Y) : 0 < (r : ℕ) := by
  have h := (mem_Ioc.mp r.property).1
  omega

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

/-- The true arithmetic point n, the stored offset, and the actual starting
position ceil(n/d) satisfy the exact same read equation. -/
theorem actual_read_numerator (Y s n : ℕ)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hdQ : (r : ℕ) ∣ C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    n + (C.site Y s r j : ℕ) =
      (r : ℕ) * (ceilIndex (r : ℕ) n + (j : ℕ)) := by
  rw [C.site_eq_ceilingSourceOffset]
  exact (ap_ceil_read_numerator (C.dilation_pos r) hdQ hn (j : ℕ)).symm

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

/-- The model count at the stored read offset is exactly the active-window
prime count of the coefficient argument, including repeated prime divisors. -/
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

theorem counts_eq_actual_read_eventually {B : ℕ} (hframe : C.FrameworkConditions B) :
    ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)),
        C.counts Y n (C.site Y s r j) =
          ((C.primes Y).filter
            (fun p => p ∣ ceilIndex (r : ℕ) n + (j : ℕ))).card := by
  filter_upwards [hframe.dilation_dvd_modulus, hframe.small_dilations] with Y hQ hw
  intro s _ n hn r j
  exact C.counts_eq_actual_read Y s n r j hw (hQ r) hn

#print axioms site_eq_ceilingSourceOffset
#print axioms actual_read_numerator
#print axioms prime_dvd_actual_read_iff
#print axioms counts_eq_actual_read
#print axioms counts_eq_actual_read_eventually

end ExponentialData
end
end LambertDigits.Resonance.Geometry.Converse
