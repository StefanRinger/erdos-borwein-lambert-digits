import LambertDigits.Divisors.UnitCoupling
import LambertDigits.Thin.EulerWeight
import LambertDigits.Thin.SparseFirstArithmetic

/-! # Finite unit probabilities

The single-divisor estimates used in `eq:pisot-unit-bound` hold on the
actual finite uniform unit sample, with no independence assumption.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Divisors

/-- The finite unit weight equals the complete Euler weight once all
prime factors of the argument occur below the cutoff. -/
theorem smallPrimeWeight_eq_div_totient {a z : ℕ} (ha : 0 < a) (haz : a ≤ z) :
    LambertDigits.Thin.smallPrimeWeight z a = (a : ℝ) / (Nat.totient a : ℝ) := by
  rw [LambertDigits.Thin.nat_div_totient_eq_prime_weight ha]
  unfold LambertDigits.Thin.smallPrimeWeight
  congr 1
  ext p
  simp only [mem_filter, LambertDigits.Thin.mem_smallPrimes, Nat.mem_primeFactors]
  constructor
  · intro hp
    exact ⟨hp.1.1, hp.2, ha.ne'⟩
  · intro hp
    exact ⟨⟨hp.1, (Nat.le_of_dvd ha hp.2.1).trans haz⟩, hp.2.1⟩

private theorem unit_castHom_eq_natCast_val {a Q : ℕ} [NeZero Q]
    (haQ : a ∣ Q) (u : (ZMod Q)ˣ) :
    ZMod.castHom haQ (ZMod a) (u : ZMod Q) = ((u : ZMod Q).val : ZMod a) := by
  have hh := congrArg (ZMod.castHom haQ (ZMod a))
    (ZMod.natCast_zmod_val (u : ZMod Q))
  simpa only [map_natCast] using hh.symm

/-- A residue-ring divisor event has its literal integer congruence form. -/
theorem unit_affine_divisibility_iff {a Q : ℕ} [NeZero Q]
    (haQ : a ∣ Q) (b : ℕ) (h : ℤ) (u : (ZMod Q)ˣ) :
    a ∣ ((b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q)).val ↔
      (a : ℤ) ∣ h + (((u : ZMod Q).val : ℕ) : ℤ) * (b : ℤ) := by
  rw [dvd_val_iff_castHom_eq_zero haQ, map_add, map_mul, map_natCast, map_intCast]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
    unit_castHom_eq_natCast_val haQ]
  exact ⟨fun hz => by simpa only [add_comm, mul_comm] using hz,
    fun hz => by simpa only [add_comm, mul_comm] using hz⟩

/-- A single unit fiber has probability at most the reciprocal of the
unit-group cardinality in the reduced modulus. -/
theorem unit_fiber_probability_le {D Q : ℕ} [NeZero D] [NeZero Q]
    (hDQ : D ∣ Q) (r : ZMod D) :
    ((univ.filter fun u : (ZMod Q)ˣ =>
      ZMod.castHom hDQ (ZMod D) (u : ZMod Q) = r).card : ℝ) /
      (Fintype.card (ZMod Q)ˣ : ℝ) ≤ 1 / (Nat.totient D : ℝ) := by
  have hQ : (0 : ℝ) < Fintype.card (ZMod Q)ˣ := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < Nat.totient D := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos D)
  apply (div_le_div_iff₀ hQ hD).mpr
  have hh := LambertDigits.Thin.units_cast_fiber_card_mul_le hDQ r
  rw [ZMod.card_units_eq_totient] at hh
  have hhR : ((univ.filter fun u : (ZMod Q)ˣ =>
      ZMod.castHom hDQ (ZMod D) (u : ZMod Q) = r).card : ℝ) *
        (Nat.totient D : ℝ) ≤ (Fintype.card (ZMod Q)ˣ : ℝ) := by exact_mod_cast hh
  simpa only [one_mul] using hhR

/-- `eq:pisot-unit-bound`: the affine divisor probability is at most
its gcd factor times the complete unit weight divided by the divisor. -/
theorem finite_units_affine_probability_le {a Q : ℕ} [NeZero Q]
    (ha : 0 < a) (haQ : a ∣ Q) (b : ℕ) (h : ℤ) :
    LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
      if a ∣ ((b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q)).val then 1 else 0) ≤
        (Nat.gcd a b : ℝ) * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
  let E : (ZMod Q)ˣ → Prop := fun u =>
    a ∣ ((b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q)).val
  let d := Nat.gcd a b
  let D := a / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hD : 0 < D := Nat.div_pos (Nat.le_of_dvd ha hda) hd
  have hDa : D ∣ a := ⟨d, (Nat.div_mul_cancel hda).symm⟩
  have hDQ : D ∣ Q := hDa.trans haQ
  let : NeZero D := ⟨hD.ne'⟩
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hareal : (0 : ℝ) < a := by exact_mod_cast ha
  have hprod : (D : ℝ) * d = a := by exact_mod_cast Nat.div_mul_cancel hda
  rw [LambertDigits.Thin.finiteMean_indicator, card_univ]
  by_cases hE : (univ.filter E).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hE
    have hu₀E := (mem_filter.mp hu₀).2
    let r : ZMod D := ZMod.castHom hDQ (ZMod D) (u₀ : ZMod Q)
    have hsub : univ.filter E ⊆ univ.filter (fun u : (ZMod Q)ˣ =>
        ZMod.castHom hDQ (ZMod D) (u : ZMod Q) = r) := by
      intro u hu
      have huE := (mem_filter.mp hu).2
      have hm := LambertDigits.Thin.progression_solutions_modEq ha
        ((unit_affine_divisibility_iff haQ b h u).mp huE)
        ((unit_affine_divisibility_iff haQ b h u₀).mp hu₀E)
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have hz := (ZMod.intCast_eq_intCast_iff _ _ D).mpr hm
      simpa only [Int.cast_natCast, r, unit_castHom_eq_natCast_val hDQ] using hz
    calc
      _ ≤ ((univ.filter fun u : (ZMod Q)ˣ =>
          ZMod.castHom hDQ (ZMod D) (u : ZMod Q) = r).card : ℝ) /
          (Fintype.card (ZMod Q)ˣ : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Nat.cast_nonneg _)
      _ ≤ 1 / (Nat.totient D : ℝ) := unit_fiber_probability_le hDQ r
      _ = LambertDigits.Thin.smallPrimeWeight Q D / (D : ℝ) := by
        rw [smallPrimeWeight_eq_div_totient hD (Nat.le_of_dvd (NeZero.pos Q) hDQ)]
        field_simp
      _ ≤ LambertDigits.Thin.smallPrimeWeight Q a / (D : ℝ) :=
        div_le_div_of_nonneg_right (LambertDigits.Thin.smallPrimeWeight_mono_of_dvd hDa) hDreal.le
      _ = (d : ℝ) * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
        apply (div_eq_div_iff hDreal.ne' hareal.ne').mpr
        rw [← hprod]
        ring
  · have hempty := not_nonempty_iff_eq_empty.mp hE
    change ((univ.filter E).card : ℝ) / (Fintype.card (ZMod Q)ˣ : ℝ) ≤ _
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight Q a))) hareal.le

/-- `eq:pisot-unit-bound`: at a nonzero shift the gcd factor is bounded
by the absolute value of the shift. -/
theorem finite_units_nonzero_shift_probability_le {a Q : ℕ} [NeZero Q]
    (ha : 0 < a) (haQ : a ∣ Q) (b : ℕ) {h : ℤ} (hh : h ≠ 0) :
    LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
      if a ∣ ((b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q)).val then 1 else 0) ≤
        (h.natAbs : ℝ) * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
  by_cases hd : (Nat.gcd a b : ℤ) ∣ h
  · have hle : Nat.gcd a b ≤ h.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hh) (Int.natCast_dvd.mp hd)
    exact (finite_units_affine_probability_le ha haQ b h).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
          (zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight Q a))) (Nat.cast_nonneg a))
  · have hempty : ∀ u : (ZMod Q)ˣ,
        ¬ a ∣ ((b : ZMod Q) * (u : ZMod Q) + (h : ZMod Q)).val := by
      intro u hu
      exact hd (LambertDigits.Thin.gcd_dvd_of_dvd_progression
        ((unit_affine_divisibility_iff haQ b h u).mp hu))
    simp only [ite_eq_right (hempty _), LambertDigits.Thin.finiteMean, sum_const_zero, zero_div]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight Q a))) (Nat.cast_nonneg a)

#print axioms smallPrimeWeight_eq_div_totient
#print axioms unit_affine_divisibility_iff
#print axioms unit_fiber_probability_le
#print axioms finite_units_affine_probability_le
#print axioms finite_units_nonzero_shift_probability_le

end LambertDigits.Divisors
