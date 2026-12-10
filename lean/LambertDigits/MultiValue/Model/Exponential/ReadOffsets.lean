import LambertDigits.MultiValue.Model.Exponential.Model
import LambertDigits.Normality.Divergence.Exponential.ReadOffsets
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CeilingAPOffsets

/-! # Actual common read offsets for the multi-value class

Only the finite read geometry and the prime-count multiplier identity are
adapted from `LambertDigits.Normality.Divergence.Exponential.ReadOffsets`; generic arithmetic lemmas
are reused unchanged. No asymptotic or density premise is used.
-/

namespace LambertDigits.MultiValue.Model.Exponential

open Finset Filter LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.ZeroBlocks
open scoped Classical
noncomputable section

namespace ModelData
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- Actual common read offset.
-/
theorem dilation_pos {Y : ℕ} (r : C.Dilation Y) : 0 < (r : ℕ) := by
  have h := (mem_Ioc.mp r.property).1
  omega

/-- Actual common read offset.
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

/-- Actual common read offset.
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

/-- Actual common read offset.
-/
theorem prime_dvd_actual_read_iff (Y s n p : ℕ) (b : Fin rank)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hDw : C.D Y ≤ C.w Y) (hp : p ∈ C.primes Y b)
    (hdQ : (r : ℕ) ∣ C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    p ∣ ceilIndex (r : ℕ) n + (j : ℕ) ↔ p ∣ n + (C.site Y s r j : ℕ) := by
  have hp' := (mem_activePrimeWindow (d.P b) (C.w Y) p (C.z Y)).mp hp
  rw [C.site_eq_ceilingSourceOffset]
  exact large_prime_dvd_ceil_read_iff hp'.1 (C.dilation_pos r)
    (mem_Ioc.mp r.property).2 (hDw.trans_lt hp'.2.2.1) hdQ hn (j : ℕ)

/-- Actual common read offset.
The model count at the stored read offset is exactly the active-window
prime count of the coefficient argument, including repeated prime divisors.
-/
theorem counts_eq_actual_read (Y s n : ℕ) (b : Fin rank)
    (r : C.Dilation Y) (j : ↥(Ioc 0 (C.J Y)))
    (hDw : C.D Y ≤ C.w Y) (hdQ : (r : ℕ) ∣ C.Q Y)
    (hn : n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s) :
    C.counts Y n (C.site Y s r j, b) =
      ((C.primes Y b).filter (fun p => p ∣ ceilIndex (r : ℕ) n + (j : ℕ))).card := by
  unfold counts
  congr 1
  apply filter_congr
  intro p hp
  exact (C.prime_dvd_actual_read_iff Y s n p b r j hDw hp hdQ hn).symm

/-- Actual common read offset.
-/
theorem counts_eq_actual_read_eventually {B : ℕ} (hframe : C.FrameConditions B) :
    ∀ᶠ Y in atTop, ∀ s ∈ range (C.Q Y),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (C.scale Y) (C.Q Y) s,
      ∀ r : C.Dilation Y, ∀ j : ↥(Ioc 0 (C.J Y)), ∀ b : Fin rank,
        C.counts Y n (C.site Y s r j, b) =
          ((C.primes Y b).filter
            (fun p => p ∣ ceilIndex (r : ℕ) n + (j : ℕ))).card := by
  filter_upwards [hframe.dilation_dvd_modulus, hframe.small_dilations] with Y hQ hw
  intro s _ n hn r j b
  exact C.counts_eq_actual_read Y s n b r j hw (hQ r) hn

end ModelData
end
end LambertDigits.MultiValue.Model.Exponential
