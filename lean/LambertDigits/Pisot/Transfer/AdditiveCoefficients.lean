import LambertDigits.Pisot.Transfer.ActiveStructure
import LambertDigits.Pisot.Transfer.ActiveRemainderScale

/-!
# The literal additive coefficient identity

The small-prime part is fixed by the source residue. The middle part
uses the complete colored count field. Only primes outside the full
window belong to the remainder record.
-/

noncomputable section
open Finset LambertDigits.Foundations.Entropy LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

theorem sum_full_color_count_weighted {B : Type} [Fintype B]
    (T : Finset ℤ) (P : Finset ℕ) (farbe : ↥P → B) (w : B → ℤ)
    (n : ℕ) (t : ↥T) :
    (∑ b : B, w b * (fullColorCount T P farbe n (t,b) : ℤ)) =
      ∑ p : ↥P, if (p.val : ℤ) ∣ (n : ℤ) + t.val then w (farbe p) else 0 := by
  simp only [fullColorCount, Nat.cast_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases hp : (p.val : ℤ) ∣ (n : ℤ) + t.val
  · simp [hp]
  · simp [hp]

theorem small_prime_sum_int_nat (f : ℕ → ℤ) (D : ℕ) {m : ℕ} (hm : 0 < m) :
    smallPrimeSumInt f D (m : ℤ) = ∑ p ∈ m.primeFactors.filter (fun p => p ≤ D), f p := by
  have he : D.primesLE.filter (fun p => p ∣ m) =
      m.primeFactors.filter (fun p => p ≤ D) := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors_of_ne_zero hm.ne']
    tauto
  simp only [smallPrimeSumInt, Int.natCast_dvd_natCast]
  rw [← sum_filter, he]

theorem prime_large_dvd_mul_iff {D d p m : ℕ}
    (hd : 0 < d) (hdD : d ≤ D) (hp : p.Prime) (hpD : D < p) :
    p ∣ d * m ↔ p ∣ m := by
  constructor
  · intro h
    rcases hp.dvd_mul.mp h with hpd | hpm
    · exact False.elim (not_le_of_gt hpD ((Nat.le_of_dvd hd hpd).trans hdD))
    · exact hpm
  · intro h
    exact dvd_mul_of_dvd_right h d

theorem active_remainder_sum_mul (f : ℕ → ℤ) {D d m : ℕ}
    (hd : 0 < d) (hdD : d ≤ D) (hm : 0 < m) (P : Finset ℕ) :
    activeRemainderSum f D P ((d * m : ℕ) : ℤ) = activeRemainderSum f D P (m : ℤ) := by
  unfold activeRemainderSum
  simp only [Int.toNat_natCast]
  congr 1
  ext p
  simp only [mem_filter, Nat.mem_primeFactors_of_ne_zero (Nat.mul_pos hd hm).ne',
    Nat.mem_primeFactors_of_ne_zero hm.ne']
  constructor
  · rintro ⟨⟨hp, hdiv⟩, hpD, hpP⟩
    exact ⟨⟨hp, (prime_large_dvd_mul_iff hd hdD hp hpD).mp hdiv⟩, hpD, hpP⟩
  · rintro ⟨⟨hp, hdiv⟩, hpD, hpP⟩
    exact ⟨⟨hp, (prime_large_dvd_mul_iff hd hdD hp hpD).mpr hdiv⟩, hpD, hpP⟩

theorem stronglyAdditiveCompanion_split_window (f : ℕ → ℤ) (D : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ D < p) {m : ℕ} (hm : 0 < m) :
    LambertDigits.Averages.stronglyAdditiveCompanion f m =
      smallPrimeSumInt f D (m : ℤ) + activeRemainderSum f D P (m : ℤ) +
        ∑ p ∈ P, if p ∣ m then f p else 0 := by
  have hinside : (m.primeFactors.filter fun p => ¬ p ≤ D).filter (fun p => p ∈ P) =
      P.filter (fun p => p ∣ m) := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors_of_ne_zero hm.ne']
    constructor
    · rintro ⟨⟨⟨hp,hpm⟩,_⟩,hpP⟩
      exact ⟨hpP,hpm⟩
    · rintro ⟨hpP,hpm⟩
      exact ⟨⟨⟨(hP p hpP).1,hpm⟩,not_le_of_gt (hP p hpP).2⟩,hpP⟩
  have houtside : (m.primeFactors.filter fun p => ¬ p ≤ D).filter (fun p => p ∉ P) =
      m.primeFactors.filter (fun p => D < p ∧ p ∉ P) := by
    ext p
    simp only [mem_filter, not_le, and_assoc]
  rw [LambertDigits.Averages.stronglyAdditiveCompanion, small_prime_sum_int_nat f D hm]
  rw [← sum_filter_add_sum_filter_not m.primeFactors (fun p => p ≤ D) f]
  rw [← sum_filter_add_sum_filter_not (m.primeFactors.filter fun p => ¬ p ≤ D)
    (fun p => p ∈ P) f, hinside, houtside]
  simp only [activeRemainderSum, Int.toNat_natCast, sum_filter]
  ring

theorem active_model_primes_eq_filter (f : ℕ → ℤ) (Y : ℝ) :
    activeModelPrimes f Y = (activeFullWindow f Y).filter (fun p => f p ≠ 0) := by
  ext p
  simp only [activeModelPrimes, activeWindowPrimes, activeFullWindow,
    mem_filter, and_assoc]

theorem active_color_sum_eq_window (f : ℕ → ℤ) (C c : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) (Y : ℝ) (n : ℕ)
    (t : ↥(activeShifts f c Y)) :
    (∑ b : ↥(primeValueAlphabet C), b.val * (activeActualCount f C c hbound Y n (t,b) : ℤ)) =
      ∑ p ∈ activeFullWindow f Y, if (p : ℤ) ∣ (n : ℤ) + t.val then f p else 0 := by
  rw [activeActualCount, sum_full_color_count_weighted]
  simp only [active_prime_color_val]
  rw [Finset.sum_coe_sort (activeModelPrimes f Y)
    (fun p : ℕ => if (p : ℤ) ∣ (n : ℤ) + t.val then f p else 0),
    active_model_primes_eq_filter, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : f p = 0 <;> simp [hp]

theorem additive_coefficient_row (f : ℕ → ℤ) (C c Y : ℝ)
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    {d n s : ℕ} (hd : 0 < d) (hdD : d ≤ activeD f Y)
    (hns : Nat.ModEq (frameworkModulus (activeD f Y)) n s)
    (hP : ∀ p ∈ activeFullWindow f Y, p.Prime ∧ activeD f Y < p)
    (j : ℤ) (hjpos : 0 < activeRowsValue d n j)
    (t : ↥(activeShifts f c Y)) (ht : t.val = activeRowsOffset d s j) :
    LambertDigits.Averages.stronglyAdditiveCompanion f (activeRowsValue d n j).toNat =
      activeGamma f (activeD f Y) d s j +
        activeRemainderSum f (activeD f Y) (activeFullWindow f Y) ((n : ℤ) + t.val) +
        ∑ b : ↥(primeValueAlphabet C),
          b.val * (activeActualCount f C c hbound Y n (t,b) : ℤ) := by
  let m := (activeRowsValue d n j).toNat
  have hm : 0 < m := by dsimp [m]; omega
  have hmz : (m : ℤ) = activeRowsValue d n j := Int.toNat_of_nonneg hjpos.le
  have hz : (n : ℤ) + t.val = ((d * m : ℕ) : ℤ) := by
    rw [ht, active_rows_offset_source_identity hd hdD hns j, Nat.cast_mul, hmz]
  have hsmall : smallPrimeSumInt f (activeD f Y) (m : ℤ) =
      activeGamma f (activeD f Y) d s j := by
    rw [hmz]
    exact active_gamma_at_source f hd hdD hns j
  have hcounts : (∑ b : ↥(primeValueAlphabet C),
      b.val * (activeActualCount f C c hbound Y n (t,b) : ℤ)) =
      ∑ p ∈ activeFullWindow f Y, if p ∣ m then f p else 0 := by
    rw [active_color_sum_eq_window, hz]
    apply sum_congr rfl
    intro p hp
    simp only [Int.natCast_dvd_natCast,
      prime_large_dvd_mul_iff hd hdD (hP p hp).1 (hP p hp).2]
  rw [hcounts, hz, active_remainder_sum_mul f hd hdD hm]
  exact (stronglyAdditiveCompanion_split_window f (activeD f Y)
    (activeFullWindow f Y) hP hm).trans (by rw [hsmall])

theorem eventually_active_full_window_prime_gt {f : ℕ → ℤ}
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ p ∈ activeFullWindow f Y,
      p.Prime ∧ activeD f Y < p := by
  filter_upwards [eventually_active_d_le_mass hdiv] with Y hD p hp
  obtain ⟨hpU,hpL⟩ := mem_filter.mp hp
  have hA1 : 1 ≤ activeMass f Y := by linarith [active_mass_ge_two f Y]
  have hA12 : activeMass f Y ≤ activeMass f Y ^ (12 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hA1 (by decide : 1 ≤ 12)
  refine ⟨Nat.prime_of_mem_primesLE hpU, ?_⟩
  have h : (activeD f Y : ℝ) < p := (hD.trans hA12).trans_lt hpL
  exact_mod_cast h

theorem eventually_additive_coefficient_row {f : ℕ → ℤ} {C c : ℝ}
    (hc : 0 < c) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in Filter.atTop, ∀ s : Fin (frameworkModulus (activeD f Y)),
      ∀ n ∈ LambertDigits.Arithmetic.Model.ModelImport.probe (activeN f Y) (frameworkModulus (activeD f Y)) s,
      ∀ d : ↥(dilations (activeD f Y)), ∀ j : ℤ,
      ∀ t : ↥(activeShifts f c Y), t.val = activeRowsOffset d.val s.val j →
      LambertDigits.Averages.stronglyAdditiveCompanion f (activeRowsValue d.val n j).toNat =
        activeGamma f (activeD f Y) d.val s.val j +
          activeRemainderSum f (activeD f Y) (activeFullWindow f Y) ((n : ℤ) + t.val) +
          ∑ b : ↥(primeValueAlphabet C),
            b.val * (activeActualCount f C c hbound Y n (t,b) : ℤ) := by
  filter_upwards [eventually_active_full_window_prime_gt hdiv,
    eventually_active_remainder_arguments hc hdiv] with Y hP hpos s n hn d j t ht
  have hns : Nat.ModEq (frameworkModulus (activeD f Y)) n s.val := by
    exact (mem_filter.mp hn).2
  have hd := dilatation_pos d.property
  have hdD := dilatation_le d.property
  have hrow : 0 < activeRowsValue d.val n j := by
    have hz := (hpos s t.val t.property n hn).1
    rw [ht, active_rows_offset_source_identity hd hdD hns j] at hz
    have hd0 : (0 : ℤ) < d.val := by exact_mod_cast hd
    exact pos_of_mul_pos_right hz hd0.le
  exact additive_coefficient_row f C c Y hbound hd hdD hns hP j hrow t ht

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.stronglyAdditiveCompanion_split_window
#print axioms LambertDigits.Pisot.Transfer.active_color_sum_eq_window
#print axioms LambertDigits.Pisot.Transfer.eventually_additive_coefficient_row
