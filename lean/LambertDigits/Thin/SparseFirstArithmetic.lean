import LambertDigits.Thin.SparseRoughness

/-! # Arithmetic preparation for the first two single-element bounds -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

theorem gcd_gcd_mul_left (a b L : ℕ) :
    Nat.gcd (Nat.gcd a (b * L)) b = Nat.gcd a b := by
  rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right b L)]

/-- After canceling the gcd, a known divisor of a product can be
assigned entirely to its second factor. -/
theorem div_gcd_dvd_of_dvd_mul {g b L : ℕ} (hg : 0 < g) (hdiv : g ∣ b * L) :
    g / Nat.gcd g b ∣ L := by
  have hd : 0 < Nat.gcd g b := Nat.gcd_pos_of_pos_left b hg
  have hcop := Nat.coprime_div_gcd_div_gcd hd
  apply hcop.dvd_of_dvd_mul_left
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ hd.ne'
  calc
    Nat.gcd g b * (b / Nat.gcd g b * L) = b * L := by
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right g b)]
    _ = g * k := hk
    _ = Nat.gcd g b * (g / Nat.gcd g b * k) := by
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left g b)]

theorem gcd_mul_quotient_dvd {a b L : ℕ} (ha : 0 < a) :
    Nat.gcd a (b * L) / Nat.gcd a b ∣ L := by
  have hh := div_gcd_dvd_of_dvd_mul (Nat.gcd_pos_of_pos_left (b * L) ha)
    (Nat.gcd_dvd_right a (b * L))
  simpa only [gcd_gcd_mul_left] using hh

theorem int_dvd_nat_mul_iff_div_gcd_dvd {a b : ℕ} (ha : 0 < a) (m : ℤ) :
    (a : ℤ) ∣ (b : ℤ) * m ↔ ((a / Nat.gcd a b : ℕ) : ℤ) ∣ m := by
  constructor
  · intro hd
    have hm : (b : ℤ) * m ≡ (b : ℤ) * 0 [ZMOD (a : ℤ)] := by
      simpa only [mul_zero] using hd.modEq_zero_int
    have hc := hm.cancel_left_div_gcd (by exact_mod_cast ha)
    have he : m ≡ 0 [ZMOD ((a / Nat.gcd a b : ℕ) : ℤ)] := by
      simpa only [Int.gcd_natCast_natCast, ← Int.natCast_ediv] using hc
    exact Int.modEq_zero_iff_dvd.mp he
  · intro hd
    have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    have hprod : a ∣ b * (a / Nat.gcd a b) := by
      obtain ⟨k, hk⟩ := hgb
      refine ⟨k, ?_⟩
      calc
        b * (a / Nat.gcd a b) = (Nat.gcd a b * k) * (a / Nat.gcd a b) :=
          congrArg (fun v => v * (a / Nat.gcd a b)) hk
        _ =
            (a / Nat.gcd a b * Nat.gcd a b) * k := by ring
        _ = a * k := by rw [Nat.div_mul_cancel hga]
    have hprodZ : (a : ℤ) ∣ (b : ℤ) * ((a / Nat.gcd a b : ℕ) : ℤ) := by
      exact_mod_cast hprod
    exact hprodZ.trans (mul_dvd_mul_left (b : ℤ) hd)

theorem smallPrimeWeight_eq_one_of_rough {z n : ℕ} (hrough : IsZRough z n) :
    smallPrimeWeight z n = 1 := by
  have hnone : (smallPrimes z).filter (fun p => p ∣ n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpz, hpn⟩ := Finset.mem_filter.mp hp
    exact (isZRough_iff_no_small_prime_divisor z n).mp hrough p hpz hpn
  simp only [smallPrimeWeight, hnone, Finset.prod_empty]

/-- Every divisor of an m formed from the first sample is z-rough. -/
theorem rough_of_dvd_unit_shift {M z h : ℕ} {m₀ t : ℤ}
    (hm₀ : m₀ ∈ unitResidueSample M (smallPrimeProduct z))
    (hdiv : (h : ℤ) ∣ m₀ + (M : ℤ) * smallPrimeProduct z * t) : IsZRough z h := by
  apply (isZRough_iff_no_small_prime_divisor z h).mpr
  intro p hp hph
  have hpP : p ∣ smallPrimeProduct z := dvd_smallPrimeProduct hp
  have hpm : (p : ℤ) ∣ m₀ + (M : ℤ) * smallPrimeProduct z * t :=
    (Int.natCast_dvd_natCast.mpr hph).trans hdiv
  have hpPZ : (p : ℤ) ∣ (smallPrimeProduct z : ℤ) := Int.natCast_dvd_natCast.mpr hpP
  have hpt : (p : ℤ) ∣ (M : ℤ) * smallPrimeProduct z * t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpPZ M) t
  have hpm₀ : (p : ℤ) ∣ m₀ := by
    simpa only [add_sub_cancel_right] using Int.dvd_sub hpm hpt
  have hpgcd := Int.dvd_coe_gcd hpm₀ hpPZ
  have hcop : Int.gcd m₀ (smallPrimeProduct z) = 1 := (Finset.mem_filter.mp hm₀).2
  rw [hcop, Nat.cast_one] at hpgcd
  exact (mem_smallPrimes.mp hp).1.not_dvd_one (Int.natCast_dvd_natCast.mp hpgcd)

end LambertDigits.Thin
