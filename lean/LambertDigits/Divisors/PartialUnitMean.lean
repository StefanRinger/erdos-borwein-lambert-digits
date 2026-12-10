import LambertDigits.Divisors.UnitMean
import LambertDigits.Divisors.ConditionalLimits

/-! # Finite laws with a fixed set of unit conditions

The conditioning modulus is fixed before the upper cutoff is removed in
`thm:pisot-large-divisors`. All constants below are uniform in the ambient
residue modulus.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Divisors

/-- The actual finite residue sample with a unit restriction modulo P. -/
def partialUnitSample {P Q : ℕ} [NeZero P] [NeZero Q] (hPQ : P ∣ Q) : Finset (ZMod Q) :=
  univ.filter fun z => IsUnit (ZMod.castHom hPQ (ZMod P) z)

/-- The fixed unit-conditioned sample is nonempty. -/
theorem partialUnitSample_nonempty {P Q : ℕ} [NeZero P] [NeZero Q] (hPQ : P ∣ Q) :
    (partialUnitSample hPQ).Nonempty := by
  refine ⟨1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  simpa only [map_one] using (isUnit_one : IsUnit (1 : ZMod P))

/-- Reducing a partially conditioned law to its conditioning modulus
is exactly the uniform full-unit law there. -/
theorem partial_unit_mean_reduce {P Q : ℕ} [NeZero P] [NeZero Q]
    (hPQ : P ∣ Q) (f : ZMod P → ℝ) :
    LambertDigits.Thin.finiteMean (partialUnitSample hPQ)
        (fun z => f (ZMod.castHom hPQ (ZMod P) z)) =
      LambertDigits.Thin.finiteMean univ (fun u : (ZMod P)ˣ => f (u : ZMod P)) := by
  obtain ⟨k, hk, hfib⟩ := LambertDigits.Thin.zmod_castHom_constant_fibers hPQ
  rw [finiteMean_units_eq_filtered]
  apply finiteMean_comp_of_constant_fibers (partialUnitSample hPQ)
    (univ.filter fun z : ZMod P => IsUnit z) (ZMod.castHom hPQ (ZMod P)) hk
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  · intro y hy
    have hyunit := (mem_filter.mp hy).2
    have he : (partialUnitSample hPQ).filter (fun z => ZMod.castHom hPQ (ZMod P) z = y) =
        univ.filter (fun z : ZMod Q => ZMod.castHom hPQ (ZMod P) z = y) := by
      ext z
      simp only [partialUnitSample, mem_filter, mem_univ, true_and]
      constructor
      · exact fun hz => hz.2
      · intro hz
        exact ⟨hz ▸ hyunit, hz⟩
    rw [he]
    exact hfib y

/-- A fixed unit condition costs at most P times the unconditioned
mean of a nonnegative function; this factor is independent of Q. -/
theorem partial_unit_mean_le_index {P Q : ℕ} [NeZero P] [NeZero Q]
    (hPQ : P ∣ Q) (F : ZMod Q → ℝ) (hF : ∀ z, 0 ≤ F z) :
    LambertDigits.Thin.finiteMean (partialUnitSample hPQ) F ≤
      (P : ℝ) * LambertDigits.Thin.finiteMean univ F := by
  obtain ⟨k, hk, hfib⟩ := LambertDigits.Thin.zmod_castHom_constant_fibers hPQ
  have htotal := LambertDigits.Thin.card_filter_preimage_of_constant_fibers
    (ZMod.castHom hPQ (ZMod P)) k hfib (fun _ => True)
  simp only [filter_true, card_univ, ZMod.card] at htotal
  have hsub : univ.filter (fun z : ZMod Q => ZMod.castHom hPQ (ZMod P) z = 1) ⊆
      partialUnitSample hPQ := by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [(mem_filter.mp hz).2]
    exact isUnit_one
  have hcard : k ≤ (partialUnitSample hPQ).card := by
    rw [← hfib 1]
    exact card_le_card hsub
  have hsum : (∑ z ∈ partialUnitSample hPQ, F z) ≤ ∑ z : ZMod Q, F z :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz hnot => hF z)
  rw [LambertDigits.Thin.finiteMean, LambertDigits.Thin.finiteMean, card_univ, ZMod.card]
  calc
    _ ≤ (∑ z : ZMod Q, F z) / (partialUnitSample hPQ).card :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ ≤ (∑ z : ZMod Q, F z) / (k : ℝ) :=
      div_le_div_of_nonneg_left (sum_nonneg fun z _ => hF z)
        (by positivity) (Nat.cast_le.mpr hcard)
    _ = _ := by
      have htotalR : (Q : ℝ) = (k : ℝ) * (P : ℝ) := by exact_mod_cast htotal
      rw [htotalR]
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P
      field_simp

private theorem residue_castHom_eq_natCast_val {a Q : ℕ} [NeZero Q]
    (haQ : a ∣ Q) (z : ZMod Q) :
    ZMod.castHom haQ (ZMod a) z = (z.val : ZMod a) := by
  have hh := congrArg (ZMod.castHom haQ (ZMod a)) (ZMod.natCast_zmod_val z)
  simpa only [map_natCast] using hh.symm

/-- Literal divisibility after an affine transformation of a residue. -/
theorem residue_affine_divisibility_iff {a Q : ℕ} [NeZero Q]
    (haQ : a ∣ Q) (b : ℕ) (h : ℤ) (z : ZMod Q) :
    a ∣ ((b : ZMod Q) * z + (h : ZMod Q)).val ↔
      (a : ℤ) ∣ h + (z.val : ℤ) * (b : ℤ) := by
  rw [dvd_val_iff_castHom_eq_zero haQ, map_add, map_mul, map_natCast, map_intCast]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, residue_castHom_eq_natCast_val haQ]
  exact ⟨fun hz => by simpa only [add_comm, mul_comm] using hz,
    fun hz => by simpa only [add_comm, mul_comm] using hz⟩

/-- The existing finite CRT fiber estimate in the partial-unit notation. -/
theorem partial_unit_fiber_probability_le {P D Q : ℕ}
    [NeZero P] [NeZero D] [NeZero Q] (hPQ : P ∣ Q) (hDQ : D ∣ Q) (r : ZMod D) :
    (((partialUnitSample hPQ).filter fun z => ZMod.castHom hDQ (ZMod D) z = r).card : ℝ) /
      (partialUnitSample hPQ).card ≤
      (Nat.gcd P D : ℝ) / ((D : ℝ) * Nat.totient (Nat.gcd P D)) := by
  simpa only [partialUnitSample, filter_filter] using
    LambertDigits.Thin.zmod_unit_fiber_proportion_le hPQ hDQ r

/-- `eq:pisot-unit-bound`: the affine divisor bound remains uniform
when only a fixed finite set of primes is restricted to units. -/
theorem partial_units_affine_probability_le {a P Q : ℕ} [NeZero P] [NeZero Q]
    (hPQ : P ∣ Q) (ha : 0 < a) (haQ : a ∣ Q) (b : ℕ) (h : ℤ) :
    LambertDigits.Thin.finiteMean (partialUnitSample hPQ) (fun z =>
      if a ∣ ((b : ZMod Q) * z + (h : ZMod Q)).val then 1 else 0) ≤
        (Nat.gcd a b : ℝ) * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
  let E : ZMod Q → Prop := fun z => a ∣ ((b : ZMod Q) * z + (h : ZMod Q)).val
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
  rw [LambertDigits.Thin.finiteMean_indicator]
  by_cases hE : ((partialUnitSample hPQ).filter E).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hE
    have hz₀E := (mem_filter.mp hz₀).2
    let r : ZMod D := ZMod.castHom hDQ (ZMod D) z₀
    have hsub : (partialUnitSample hPQ).filter E ⊆
        (partialUnitSample hPQ).filter (fun z => ZMod.castHom hDQ (ZMod D) z = r) := by
      intro z hz
      have hzE := (mem_filter.mp hz).2
      have hm := LambertDigits.Thin.progression_solutions_modEq ha
        ((residue_affine_divisibility_iff haQ b h z).mp hzE)
        ((residue_affine_divisibility_iff haQ b h z₀).mp hz₀E)
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp hz).1, ?_⟩
      have he := (ZMod.intCast_eq_intCast_iff _ _ D).mpr hm
      simpa only [Int.cast_natCast, r, residue_castHom_eq_natCast_val hDQ] using he
    let g := Nat.gcd P D
    have hg : 0 < g := Nat.gcd_pos_of_pos_right P hD
    have hga : g ∣ a := (Nat.gcd_dvd_right P D).trans hDa
    calc
      _ ≤ (((partialUnitSample hPQ).filter fun z =>
          ZMod.castHom hDQ (ZMod D) z = r).card : ℝ) / (partialUnitSample hPQ).card :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Nat.cast_nonneg _)
      _ ≤ (g : ℝ) / ((D : ℝ) * Nat.totient g) := partial_unit_fiber_probability_le hPQ hDQ r
      _ = LambertDigits.Thin.smallPrimeWeight Q g / (D : ℝ) := by
        rw [smallPrimeWeight_eq_div_totient hg (Nat.le_of_dvd (NeZero.pos Q) (hga.trans haQ))]
        ring
      _ ≤ LambertDigits.Thin.smallPrimeWeight Q a / (D : ℝ) :=
        div_le_div_of_nonneg_right (LambertDigits.Thin.smallPrimeWeight_mono_of_dvd hga) hDreal.le
      _ = (d : ℝ) * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
        apply (div_eq_div_iff hDreal.ne' hareal.ne').mpr
        rw [← hprod]
        ring
  · have hempty := not_nonempty_iff_eq_empty.mp hE
    change (((partialUnitSample hPQ).filter E).card : ℝ) / (partialUnitSample hPQ).card ≤ _
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight Q a))) hareal.le

/-- At every nonzero shift the uniform partial-unit bound has only
an absolute-shift factor, independent of the centre multiplier. -/
theorem partial_units_nonzero_shift_probability_le {a P Q : ℕ} [NeZero P] [NeZero Q]
    (hPQ : P ∣ Q) (ha : 0 < a) (haQ : a ∣ Q) (b : ℕ) {h : ℤ} (hh : h ≠ 0) :
    LambertDigits.Thin.finiteMean (partialUnitSample hPQ) (fun z =>
      if a ∣ ((b : ZMod Q) * z + (h : ZMod Q)).val then 1 else 0) ≤
        (h.natAbs : ℝ) * LambertDigits.Thin.smallPrimeWeight Q a / (a : ℝ) := by
  by_cases hd : (Nat.gcd a b : ℤ) ∣ h
  · have hle : Nat.gcd a b ≤ h.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hh) (Int.natCast_dvd.mp hd)
    exact (partial_units_affine_probability_le hPQ ha haQ b h).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
          (zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight Q a))) (Nat.cast_nonneg a))
  · have hempty : ∀ z : ZMod Q,
        ¬ a ∣ ((b : ZMod Q) * z + (h : ZMod Q)).val := by
      intro z hz
      exact hd (LambertDigits.Thin.gcd_dvd_of_dvd_progression
        ((residue_affine_divisibility_iff haQ b h z).mp hz))
    simp only [ite_eq_right (hempty _), LambertDigits.Thin.finiteMean, sum_const_zero, zero_div]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans (LambertDigits.Thin.one_le_smallPrimeWeight Q a))) (Nat.cast_nonneg a)

#print axioms partialUnitSample_nonempty
#print axioms partial_unit_mean_reduce
#print axioms partial_unit_mean_le_index
#print axioms residue_affine_divisibility_iff
#print axioms partial_unit_fiber_probability_le
#print axioms partial_units_affine_probability_le
#print axioms partial_units_nonzero_shift_probability_le

end LambertDigits.Divisors
