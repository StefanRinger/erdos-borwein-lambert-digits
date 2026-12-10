import LambertDigits.Thin.DisksValuations
import Mathlib.Data.Int.ModEq

/-! # The prime-power comparison window

Finite arithmetic for the first comparison in `thm:pisot-large-divisors`
including negative integer shifts.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- The change made in the distinguished prime coordinate. -/
def centerShift (p v : ℕ) : ℕ := p ^ (v - 1) * (p / 2)

/-- The comparison shift is strictly between zero and the distinguished power. -/
theorem centerShift_pos_lt {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    0 < centerShift p v ∧ centerShift p v < p ^ v := by
  have hh : 0 < p / 2 := Nat.div_pos hp.two_le (by decide)
  have hlt : p / 2 < p := Nat.div_lt_self hp.pos (by decide)
  constructor
  · exact mul_pos (pow_pos hp.pos _) hh
  · have hpow : p ^ v = p ^ (v - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hv]
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos _)

/-- The new exceptional residue is at least one third of the power away. -/
theorem centerShift_three_mul_lower {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    p ^ v ≤ 3 * centerShift p v := by
  have hh : p ≤ 3 * (p / 2) := by
    have hrem := Nat.mod_lt p (by decide : 0 < 2)
    have hdecomp := Nat.mod_add_div p 2
    have hhalf : 0 < p / 2 := Nat.div_pos hp.two_le (by decide)
    omega
  have h := Nat.mul_le_mul_left (p ^ (v - 1)) hh
  have hpow : p ^ v = p ^ (v - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hv]
  simpa only [hpow, centerShift, mul_assoc, mul_comm, mul_left_comm] using h

/-- The comparison shift is at most half the distinguished power. -/
theorem centerShift_two_mul_upper {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    2 * centerShift p v ≤ p ^ v := by
  have hh : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
  have h := Nat.mul_le_mul_left (p ^ (v - 1)) hh
  have hpow : p ^ v = p ^ (v - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hv]
  simpa only [hpow, centerShift, mul_assoc, mul_comm, mul_left_comm] using h

/-- The distinguished shift has exactly one fewer factor of p. -/
theorem centerShift_factorization {p v : ℕ} (hp : p.Prime) :
    (centerShift p v).factorization p = v - 1 := by
  have hh : 0 < p / 2 := Nat.div_pos hp.two_le (by decide)
  have hlt : p / 2 < p := Nat.div_lt_self hp.pos (by decide)
  have hnot : ¬ p ∣ p / 2 := by
    intro hd
    exact (Nat.le_of_dvd hh hd).not_gt hlt
  rw [centerShift, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hh.ne',
    Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]

/-- Congruence below a common excluded next power preserves every
prime-power divisibility test, without restricting signs. -/
theorem power_divisibility_iff_of_difference
    {p v : ℕ} (hv : 1 ≤ v) (x y : ℤ)
    (hdiff : (p : ℤ) ^ (v - 1) ∣ y - x)
    (hx : ¬ (p : ℤ) ^ v ∣ x) (hy : ¬ (p : ℤ) ^ v ∣ y) :
    ∀ e : ℕ, (p : ℤ) ^ e ∣ x ↔ (p : ℤ) ^ e ∣ y := by
  intro e
  by_cases he : e ≤ v - 1
  · have hd : (p : ℤ) ^ e ∣ y - x := (pow_dvd_pow (p : ℤ) he).trans hdiff
    constructor
    · intro h
      simpa only [add_sub_cancel] using dvd_add h hd
    · intro h
      have hh := dvd_sub h hd
      simpa only [sub_sub_cancel] using hh
  · have hve : v ≤ e := by omega
    constructor
    · intro h
      exact (hx ((pow_dvd_pow (p : ℤ) hve).trans h)).elim
    · intro h
      exact (hy ((pow_dvd_pow (p : ℤ) hve).trans h)).elim

/-- The shifted integer lies strictly inside one complete positive period. -/
theorem offcenter_shift_bounds {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v)
    (h : ℤ) (hwindow : 3 * h.natAbs < p ^ v) :
    0 < h + centerShift p v ∧ h + centerShift p v < (p : ℤ) ^ v := by
  have hlo : (p : ℤ) ^ v ≤ 3 * (centerShift p v : ℤ) := by
    exact_mod_cast centerShift_three_mul_lower hp hv
  have hhi : 2 * (centerShift p v : ℤ) ≤ (p : ℤ) ^ v := by
    exact_mod_cast centerShift_two_mul_upper hp hv
  have hwin : 3 * (h.natAbs : ℤ) < (p : ℤ) ^ v := by exact_mod_cast hwindow
  have hleft : -(h.natAbs : ℤ) ≤ h := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le h
  have hright : h ≤ (h.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    exact le_abs_self h
  constructor <;> omega

/-- At an integer center divisible by the power, its rational numerator
has the same congruence as the integer shift. -/
theorem linearNumerator_pow_dvd_iff
    {p v m : ℕ} (hm : p ^ v ∣ m) (h : ℤ) :
    (p : ℤ) ^ v ∣ (m : ℤ) + (m + 1) * h ↔ (p : ℤ) ^ v ∣ h := by
  have hmi : (p : ℤ) ^ v ∣ (m : ℤ) := by exact_mod_cast hm
  have hd : (p : ℤ) ^ v ∣ (m : ℤ) + (m + 1) * h - h := by
    convert dvd_mul_of_dvd_left hmi (h + 1) using 1 <;> ring
  constructor
  · intro hn
    simpa only [sub_sub_cancel] using dvd_sub hn hd
  · intro hh
    simpa only [add_sub_cancel] using dvd_add hh hd

/-- All p-power divisibility tests agree away from the center in the
strict window used by the first comparison.
-/
theorem offcenter_numerator_power_divisibility
    {p v m : ℕ} (hp : p.Prime) (hv : 1 ≤ v) (hm : p ^ v ∣ m)
    (h : ℤ) (hh : h ≠ 0) (hwindow : 3 * h.natAbs < p ^ v) :
    ∀ e : ℕ,
      (p : ℤ) ^ e ∣ (m : ℤ) + (m + 1) * h ↔
      (p : ℤ) ^ e ∣ (m : ℤ) + (m + 1) * (h + centerShift p v) := by
  have hnot : ¬ (p : ℤ) ^ v ∣ h := by
    intro hd
    have hle := Int.natAbs_le_of_dvd_ne_zero hd hh
    simp only [Int.natAbs_pow, Int.natAbs_natCast] at hle
    omega
  have hshift := offcenter_shift_bounds hp hv h hwindow
  have hnotShift : ¬ (p : ℤ) ^ v ∣ h + centerShift p v := by
    intro hd
    have hle := Int.natAbs_le_of_dvd_ne_zero hd hshift.1.ne'
    have hle' : (p : ℤ) ^ v ≤ h + centerShift p v := by
      have hc : (((p : ℤ) ^ v).natAbs : ℤ) ≤
          ((h + centerShift p v).natAbs : ℤ) := by exact_mod_cast hle
      simpa only [Int.natCast_natAbs,
        abs_of_nonneg (pow_nonneg (Int.natCast_nonneg p) v), abs_of_pos hshift.1] using hc
    exact hle'.not_gt hshift.2
  apply power_divisibility_iff_of_difference hv
  · refine ⟨(m + 1 : ℤ) * (p / 2 : ℕ), ?_⟩
    simp only [centerShift, Nat.cast_mul, Nat.cast_pow]
    ring
  · exact mt (linearNumerator_pow_dvd_iff hm h).mp hnot
  · exact mt (linearNumerator_pow_dvd_iff hm (h + centerShift p v)).mp hnotShift

/-- The central numerator has exactly the required lowered valuation. -/
theorem changed_center_factorization
    {p v m : ℕ} (hp : p.Prime) (hv : 1 ≤ v) (hm : 0 < m)
    (hmv : m.factorization p = v) :
    (m + (m + 1) * centerShift p v).factorization p = v - 1 := by
  have hpm : p ∣ m := by
    apply (hp.dvd_iff_one_le_factorization hm.ne').mpr
    omega
  have hnot : ¬ p ∣ m + 1 := by
    intro hd
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hpm).mpr hd
    have hle := Nat.le_of_dvd (by decide : 0 < 1) h1
    have := hp.two_le
    omega
  apply LambertDigits.Thin.factorization_slice_center hp hv hm
    (mul_pos (by omega) (centerShift_pos_lt hp hv).1) hmv
  rw [Nat.factorization_mul (by omega) (centerShift_pos_lt hp hv).1.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot,
    centerShift_factorization hp, zero_add]

#print axioms centerShift_pos_lt
#print axioms centerShift_three_mul_lower
#print axioms centerShift_two_mul_upper
#print axioms centerShift_factorization
#print axioms power_divisibility_iff_of_difference
#print axioms offcenter_shift_bounds
#print axioms linearNumerator_pow_dvd_iff
#print axioms offcenter_numerator_power_divisibility
#print axioms changed_center_factorization

end LambertDigits.Divisors
