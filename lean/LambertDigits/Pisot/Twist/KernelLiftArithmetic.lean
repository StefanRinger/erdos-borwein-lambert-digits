import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The relative residue lift and the signed cofactors

A lift is encoded by a digit in Fin k₀. Every decoded value is therefore
compatible with the original residue class. The congruence after division
holds over the integers and thus also at the backward positions of the
common bilateral cut.
-/

namespace LambertDigits.Pisot.Twist

def relativeResidueLift (k₀ Q s : ℕ) (r : Fin k₀) : ℕ := s + Q * r.val

def sourceLiftDigit (k₀ : ℕ) (hk : 0 < k₀) (Q n : ℕ) : Fin k₀ :=
  ⟨(n / Q) % k₀, Nat.mod_lt _ hk⟩

theorem relativeResidueLift_modEq (k₀ Q s : ℕ) (r : Fin k₀) :
    Nat.ModEq Q (relativeResidueLift k₀ Q s r) s := by
  dsimp only [relativeResidueLift, Nat.ModEq]
  simp

theorem relativeResidueLift_lt {k₀ Q s : ℕ} (hs : s < Q) (r : Fin k₀) :
    relativeResidueLift k₀ Q s r < k₀ * Q := by
  have hr : r.val + 1 ≤ k₀ := Nat.succ_le_of_lt r.isLt
  have hmul := Nat.mul_le_mul_left Q hr
  dsimp only [relativeResidueLift]
  nlinarith

theorem relativeResidueLift_injective {k₀ Q s : ℕ} (hQ : 0 < Q) :
    Function.Injective (relativeResidueLift k₀ Q s) := by
  intro r t h
  apply Fin.ext
  have hm : Q * r.val = Q * t.val := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_left hQ hm

/-- The source integer and the total decoded lift agree modulo k₀ Q. -/
theorem sourceLift_modEq {k₀ Q s n : ℕ} (hk : 0 < k₀)
    (hs : s < Q) (hns : Nat.ModEq Q n s) :
    Int.ModEq ((k₀ : ℤ) * (Q : ℤ)) (n : ℤ)
      (relativeResidueLift k₀ Q s (sourceLiftDigit k₀ hk Q n) : ℤ) := by
  have hres : n % Q = s := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hs] using hns
  have hn : n = s + Q * (n / Q) := by
    calc
      n = n % Q + Q * (n / Q) := (Nat.mod_add_div n Q).symm
      _ = s + Q * (n / Q) := by rw [hres]
  have hnz : (n : ℤ) = (s : ℤ) + (Q : ℤ) * (n / Q : ℕ) := by
    exact_mod_cast hn
  have hqz : ((n / Q : ℕ) : ℤ) = ((n / Q) % k₀ : ℕ) +
      (k₀ : ℤ) * ((n / Q) / k₀ : ℕ) := by
    exact_mod_cast (Nat.mod_add_div (n / Q) k₀).symm
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(((n / Q) / k₀ : ℕ) : ℤ), ?_⟩
  simp only [relativeResidueLift, sourceLiftDigit, Nat.cast_add, Nat.cast_mul]
  rw [hnz, hqz]
  ring

/-- On its original residue class the relative lift is exactly the
canonical remainder modulo k₀ Q used in the paper. -/
theorem sourceLift_eq_remainder {k₀ Q s n : ℕ} (hk : 0 < k₀)
    (hs : s < Q) (hns : Nat.ModEq Q n s) :
    relativeResidueLift k₀ Q s (sourceLiftDigit k₀ hk Q n) = n % (k₀ * Q) := by
  have h : Nat.ModEq (k₀ * Q) n
      (relativeResidueLift k₀ Q s (sourceLiftDigit k₀ hk Q n)) :=
    Int.natCast_modEq_iff.mp (by
      simpa only [Nat.cast_mul] using sourceLift_modEq hk hs hns)
  exact ((show n % (k₀ * Q) =
      relativeResidueLift k₀ Q s (sourceLiftDigit k₀ hk Q n) % (k₀ * Q) from h).trans
    (Nat.mod_eq_of_lt (relativeResidueLift_lt hs _))).symm

/-- Division is performed only after the divisibilities of both signed
numerators have been established. -/
theorem signedCofactor_modEq {k₀ Q d n s t : ℤ}
    (hd : d ≠ 0) (hdQ : d ∣ Q)
    (hns : Int.ModEq (k₀ * Q) n s)
    (hnd : d ∣ n + t) (hsd : d ∣ s + t) :
    Int.ModEq k₀ ((n + t) / d) ((s + t) / d) := by
  have hsmall : Int.ModEq (k₀ * d) n s :=
    hns.of_dvd (mul_dvd_mul (dvd_refl k₀) hdQ)
  have hadd := hsmall.add_right t
  have hmul : Int.ModEq (d * k₀)
      (d * ((n + t) / d)) (d * ((s + t) / d)) := by
    simpa only [mul_comm d k₀, Int.mul_ediv_cancel' hnd,
      Int.mul_ediv_cancel' hsd] using hadd
  exact Int.ModEq.mul_left_cancel' hd hmul

theorem periodic_eq_of_intModEq {χ : ℤ → ℤ} {k₀ a b : ℤ}
    (hχ : Function.Periodic χ k₀) (hab : Int.ModEq k₀ a b) : χ a = χ b := by
  obtain ⟨z, hz⟩ := hab.dvd
  have hb : b = a + z * k₀ := by
    calc
      b = a + (b - a) := by ring
      _ = a + k₀ * z := by rw [hz]
      _ = a + z * k₀ := by ring
  rw [hb]
  exact (hχ.int_mul z a).symm

theorem periodic_signedCofactor_eq {χ : ℤ → ℤ} {k₀ Q d n s t : ℤ}
    (hχ : Function.Periodic χ k₀) (hd : d ≠ 0) (hdQ : d ∣ Q)
    (hns : Int.ModEq (k₀ * Q) n s)
    (hnd : d ∣ n + t) (hsd : d ∣ s + t) :
    χ ((n + t) / d) = χ ((s + t) / d) :=
  periodic_eq_of_intModEq hχ (signedCofactor_modEq hd hdQ hns hnd hsd)

/-- Roughness eliminates every common prime divisor with the fixed period.
The eventual inequality k₀ ≤ D is sufficient and avoids a separate maximum
over the prime divisors of k₀. -/
theorem rough_int_gcd_eq_one {D k₀ : ℕ} {x : ℤ}
    (hk : 0 < k₀) (hkD : k₀ ≤ D)
    (hrough : ∀ p : ℕ, p.Prime → p ≤ D → ¬ (p : ℤ) ∣ x) :
    Int.gcd x (k₀ : ℤ) = 1 := by
  by_contra hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpg' : p ∣ Nat.gcd x.natAbs k₀ := by
    simpa only [Int.gcd_def, Int.natAbs_natCast] using hpg
  have hpx : p ∣ x.natAbs := hpg'.trans (Nat.gcd_dvd_left _ _)
  have hpk : p ∣ k₀ := hpg'.trans (Nat.gcd_dvd_right _ _)
  exact hrough p hp ((Nat.le_of_dvd hk hpk).trans hkD) (Int.natCast_dvd.mpr hpx)

theorem rough_of_intModEq {D : ℕ} {Q x y : ℤ}
    (hQ : ∀ p : ℕ, p.Prime → p ≤ D → (p : ℤ) ∣ Q)
    (hxy : Int.ModEq Q x y)
    (hy : ∀ p : ℕ, p.Prime → p ≤ D → ¬ (p : ℤ) ∣ y) :
    ∀ p : ℕ, p.Prime → p ≤ D → ¬ (p : ℤ) ∣ x := by
  intro p hp hpD hpx
  exact hy p hp hpD ((hxy.of_dvd (hQ p hp hpD)).dvd_iff.mp hpx)

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.sourceLift_modEq
#print axioms LambertDigits.Pisot.Twist.sourceLift_eq_remainder
#print axioms LambertDigits.Pisot.Twist.signedCofactor_modEq
#print axioms LambertDigits.Pisot.Twist.periodic_signedCofactor_eq
#print axioms LambertDigits.Pisot.Twist.rough_int_gcd_eq_one
