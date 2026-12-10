import LambertDigits.Divisors.ComparisonResidues
import LambertDigits.Divisors.FiniteConditionalMoment

/-! # Divisor coefficients on compatible finite residue patterns

The definitions use only finite residue rings. A positive integer bound
for all pattern divisors makes the limiting coefficient a finite sum.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: the literal finite divisor cutoff
evaluated on a compatible residue pattern.
-/
def patternCutoff (c : ℕ → ℤ) (r : PositiveResidues) (R : ℕ) (h : ℤ) : ℤ :=
  ∑ a ∈ Icc 1 R, if patternDivides r a h then c a else 0

/-- `eq:pisot-trace-filter`: the complete pattern coefficient
when every divisor divides a supplied positive integer.
-/
def patternDivisorSum (c : ℕ → ℤ) (r : PositiveResidues) (D : ℕ) (h : ℤ) : ℤ :=
  ∑ a ∈ D.divisors, if patternDivides r a h then c a else 0

/-- `eq:pisot-residue-moment`: integer shifts commute exactly
with finite-residue divisibility.
-/
theorem dvd_int_shift_iff_dvd_val {a Q : ℕ} [NeZero Q]
    (haQ : a ∣ Q) (z : ZMod Q) (h : ℤ) :
    (a : ℤ) ∣ (z.val : ℤ) + h ↔ a ∣ (z + (h : ZMod Q)).val := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,
    dvd_val_iff_castHom_eq_zero haQ, map_add, map_intCast,
    Int.cast_add, Int.cast_natCast, ZMod.natCast_val]
  rfl

/-- `eq:pisot-trace-filter`: the pattern cutoff equals the
paper's actual periodic integer cutoff at any sufficiently large modulus.
-/
theorem patternCutoff_eq_periodic (c : ℕ → ℤ)
    (r : PositiveResidues) (hr : CompatiblePositiveResidues r)
    (R Q : ℕ) [NeZero Q]
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ R → a ∣ Q) (h : ℤ) :
    patternCutoff c r R h =
      LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R ((r Q).val + h) := by
  apply sum_congr rfl
  intro a ha
  obtain ⟨ha0, haR⟩ := mem_Icc.mp ha
  rw [patternDivides_iff_dvd_val r hr ha0 (hperiod a ha0 haR),
    ← dvd_int_shift_iff_dvd_val (hperiod a ha0 haR)]
  by_cases hd : (a : ℤ) ∣ (r Q).val + h <;> simp [hd]

/-- `eq:pisot-trace-filter`: once the cutoff contains a common
divisor bound, the pattern coefficient has stabilized exactly.
-/
theorem patternCutoff_eq_divisorSum (c : ℕ → ℤ) (r : PositiveResidues)
    {D R : ℕ} (hD : 0 < D) (hDR : D ≤ R) (h : ℤ)
    (hdiv : ∀ a : ℕ, patternDivides r a h → a ∣ D) :
    patternCutoff c r R h = patternDivisorSum c r D h := by
  unfold patternCutoff patternDivisorSum
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨ha, hp⟩
    exact ⟨⟨hdiv a hp, hD.ne'⟩, hp⟩
  · rintro ⟨⟨had, _⟩, hp⟩
    exact ⟨⟨hp.1, (Nat.le_of_dvd hD had).trans hDR⟩, hp⟩

/-- `eq:pisot-trace-filter`: every finite pattern cutoff is
dominated by the whole positive divisor sum at a common divisor bound.
-/
theorem abs_patternCutoff_le (c : ℕ → ℤ) (r : PositiveResidues)
    {D : ℕ} (hD : 0 < D) (R : ℕ) (h : ℤ)
    (hdiv : ∀ a : ℕ, patternDivides r a h → a ∣ D) :
    |(patternCutoff c r R h : ℝ)| ≤ positiveDivisorTail c 0 D := by
  rw [patternCutoff, ← sum_filter, Int.cast_sum,
    positiveDivisorTail_zero_cutoff]
  calc
    _ ≤ ∑ a ∈ (Icc 1 R).filter (fun a => patternDivides r a h), |(c a : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact Nat.mem_divisors.mpr ⟨hdiv a (mem_filter.mp ha).2, hD.ne'⟩
      · intro a ha hnot
        exact abs_nonneg _

/-- `eq:pisot-trace-filter`: the stabilized coefficient has
the same whole-divisor bound.
-/
theorem abs_patternDivisorSum_le (c : ℕ → ℤ) (r : PositiveResidues)
    {D : ℕ} (hD : 0 < D) (h : ℤ)
    (hdiv : ∀ a : ℕ, patternDivides r a h → a ∣ D) :
    |(patternDivisorSum c r D h : ℝ)| ≤ positiveDivisorTail c 0 D := by
  rw [← patternCutoff_eq_divisorSum c r hD le_rfl h hdiv]
  exact abs_patternCutoff_le c r hD D h hdiv

/-- `eq:pisot-trace-filter`: two integer cutoffs differ by
the exact finite interval of remaining divisibility indicators.
-/
theorem periodicCutoff_sub_eq (c : ℕ → ℤ) {R T : ℕ} (hRT : R ≤ T) (z : ℤ) :
    LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T z - LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R z =
      ∑ a ∈ Ioc R T, if (a : ℤ) ∣ z then c a else 0 := by
  have hsub : Icc 1 R ⊆ Icc 1 T := Icc_subset_Icc_right hRT
  have hdiff : (Icc 1 T \ Icc 1 R : Finset ℕ) = Ioc R T := by
    apply Finset.ext
    intro a
    rw [Finset.mem_sdiff]
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  unfold LambertDigits.Pisot.Geometry.periodicDivisorCutoff
  rw [← sum_sdiff_eq_sub hsub, hdiff]

/-- `eq:pisot-residue-moment`: the signed difference of two
periodic cutoffs is bounded by the entire positive finite residue tail.
-/
theorem abs_periodicCutoff_sub_le_residueTail (c : ℕ → ℤ)
    {R T Q : ℕ} [NeZero Q] (hRT : R ≤ T)
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q)
    (z : ZMod Q) (h : ℤ) :
    |((LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T (z.val + h) -
        LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (z.val + h) : ℤ) : ℝ)| ≤
      residueTail c R T Q (z + (h : ZMod Q)) := by
  rw [periodicCutoff_sub_eq c hRT, Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a ha
  obtain ⟨haR, haT⟩ := mem_Ioc.mp ha
  simp only [dvd_int_shift_iff_dvd_val (hperiod a (by omega) haT)]
  split_ifs <;> simp

/-- `eq:pisot-trace-filter`: equal finite residues give equal
values for every integer-periodic multiplier.
-/
theorem periodic_eq_of_zmod_eq {A : Type*} (χ : ℤ → A) {d : ℕ}
    (hχ : Function.Periodic χ (d : ℤ)) {a b : ℤ}
    (he : (a : ZMod d) = (b : ZMod d)) : χ a = χ b := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b d).mp he
  have hb : b = a + k * (d : ℤ) := by nlinarith
  rw [hb]
  exact (hχ.int_mul k a).symm

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.dvd_int_shift_iff_dvd_val
#print axioms LambertDigits.Divisors.patternCutoff_eq_periodic
#print axioms LambertDigits.Divisors.patternCutoff_eq_divisorSum
#print axioms LambertDigits.Divisors.abs_patternCutoff_le
#print axioms LambertDigits.Divisors.abs_patternDivisorSum_le
#print axioms LambertDigits.Divisors.periodicCutoff_sub_eq
#print axioms LambertDigits.Divisors.abs_periodicCutoff_sub_le_residueTail
#print axioms LambertDigits.Divisors.periodic_eq_of_zmod_eq
