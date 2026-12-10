import LambertDigits.Arithmetic.Model.ModelUniformTV
import LambertDigits.Arithmetic.Model.ModelOffsetTransport
import LambertDigits.Arithmetic.Model.ModelProductCoupling

/-!
# Exact transport of integer shifts

A common, sufficiently large multiple of all window primes translates
every integer shift into ℕ. It changes neither the divisibility
indicators nor the diameter. In particular, the source, its residue
class and the interval `(N,2N]` remain exactly the same. The uniform
interface for natural shifts imposes no absolute bound on the shifts;
it therefore suffices for this transport.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Sieve
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.DiscreteDistribution

/-- A multiple of all window primes, large enough for every negative shift.
Empty sets are included through the empty product. -/
def shiftShift (T : Finset ℤ) (P : Finset ℕ) : ℕ :=
  (∏ p ∈ P, p) * T.sup Int.natAbs

/-- The integer shift after the common translation. -/
def natShift (T : Finset ℤ) (P : Finset ℕ) (t : ℤ) : ℕ :=
  ((shiftShift T P : ℤ) + t).toNat

/-- The set actually used for the existing model interface. -/
def natShifts (T : Finset ℤ) (P : Finset ℕ) : Finset ℕ :=
  T.image (natShift T P)

theorem prime_dvd_shift_shift (T : Finset ℤ) (P : Finset ℕ)
    {p : ℕ} (hp : p ∈ P) : p ∣ shiftShift T P := by
  unfold shiftShift
  exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun q : ℕ => q) hp) _

theorem nat_abs_le_shift_shift (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {t : ℤ} (ht : t ∈ T) :
    t.natAbs ≤ shiftShift T P := by
  have hprod : 1 ≤ ∏ p ∈ P, p := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact ne_of_gt (Finset.prod_pos (fun p hp => (hP p hp).pos))
  calc
    t.natAbs ≤ T.sup Int.natAbs := le_sup ht
    _ = 1 * T.sup Int.natAbs := by simp
    _ ≤ (∏ p ∈ P, p) * T.sup Int.natAbs := Nat.mul_le_mul_right _ hprod

theorem shifted_shift_nonneg (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {t : ℤ} (ht : t ∈ T) :
    (0 : ℤ) ≤ (shiftShift T P : ℤ) + t := by
  have hmax : (t.natAbs : ℤ) ≤ (shiftShift T P : ℤ) := by
    exact_mod_cast nat_abs_le_shift_shift T P hP ht
  have hneg : -(t.natAbs : ℤ) ≤ t := by
    simpa only [Int.natCast_natAbs] using neg_abs_le t
  omega

theorem nat_shift_int_cast (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {t : ℤ} (ht : t ∈ T) :
    (natShift T P t : ℤ) = (shiftShift T P : ℤ) + t :=
  Int.toNat_of_nonneg (shifted_shift_nonneg T P hP ht)

theorem nat_shift_real_cast (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {t : ℤ} (ht : t ∈ T) :
    (natShift T P t : ℝ) = (shiftShift T P : ℝ) + (t : ℝ) := by
  exact_mod_cast nat_shift_int_cast T P hP ht

theorem nat_shift_inj_on (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) : Set.InjOn (natShift T P) T := by
  intro t ht u hu heq
  have h := congrArg (fun n : ℕ => (n : ℤ)) heq
  rw [nat_shift_int_cast T P hP ht, nat_shift_int_cast T P hP hu] at h
  omega

/-- The translation retains every coordinate exactly once. -/
def shiftToNat (T : Finset ℤ) (P : Finset ℕ) : ↥T → ↥(natShifts T P) :=
  fun t => ⟨natShift T P t.val, mem_image.mpr ⟨t.val, t.property, rfl⟩⟩

theorem shift_to_nat_bijective (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) : Function.Bijective (shiftToNat T P) := by
  constructor
  · intro t u h
    apply Subtype.ext
    exact nat_shift_inj_on T P hP t.property u.property (congrArg Subtype.val h)
  · intro v
    obtain ⟨t, ht, hv⟩ := mem_image.mp v.property
    exact ⟨⟨t, ht⟩, Subtype.ext hv⟩

def shiftEquiv (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) : ↥T ≃ ↥(natShifts T P) :=
  Equiv.ofBijective (shiftToNat T P) (shift_to_nat_bijective T P hP)

@[simp] theorem shift_equiv_val (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (t : ↥T) :
    (shiftEquiv T P hP t).val = natShift T P t.val := rfl

theorem nat_shifts_card (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) : (natShifts T P).card = T.card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (shiftEquiv T P hP)).symm

/-- The strict real diameter bound remains literally the same. -/
theorem nat_shifts_diameter (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D : ℝ}
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < D) :
    ∀ t ∈ natShifts T P, ∀ u ∈ natShifts T P, |(t : ℝ) - u| < D := by
  intro t ht u hu
  obtain ⟨t₀, ht₀, rfl⟩ := mem_image.mp ht
  obtain ⟨u₀, hu₀, rfl⟩ := mem_image.mp hu
  rw [nat_shift_real_cast T P hP ht₀, nat_shift_real_cast T P hP hu₀,
    add_sub_add_left_eq_sub]
  exact hdiam t₀ ht₀ u₀ hu₀

/-- Divisibility after translation: the source and prime remain unchanged. -/
theorem nat_shift_divisible_iff (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) {t : ℤ} (ht : t ∈ T)
    {p : ℕ} (hp : p ∈ P) :
    p ∣ n + natShift T P t ↔ (p : ℤ) ∣ (n : ℤ) + t := by
  have hC : (p : ℤ) ∣ (shiftShift T P : ℤ) := by
    exact_mod_cast prime_dvd_shift_shift T P hp
  rw [nat_dvd_add_iff_int_dvd_add, nat_shift_int_cast T P hP ht]
  rw [show (n : ℤ) + ((shiftShift T P : ℤ) + t) =
    ((n : ℤ) + t) + (shiftShift T P : ℤ) by ring]
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using dvd_sub h hC
  · intro h
    exact dvd_add h hC

/-- The actual prime counts agree exactly under the coordinate equivalence. -/
theorem full_count_eq_nat_count (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (t : ↥T) :
    fullCount T P n t = count (natShifts T P) P n (shiftEquiv T P hP t) := by
  unfold fullCount count
  rw [shift_equiv_val]
  congr 1
  apply filter_congr
  intro p hp
  exact (nat_shift_divisible_iff T P hP n t.property hp).symm

/-- The transported coupling again contains the actual source `n`.
The entire Poisson product and global error probability occur explicitly
in its fields, even for empty sets of shifts or primes. -/
structure IntegerModelCoupling (N xi : ℝ) (Q : ℕ) (T : Finset ℤ)
    (P : Finset ℕ) (s : Fin Q) where
  law : DiscreteDistribution (ℕ × (↥T → ℕ))
  arith_marginal : ∀ n, (∑' z, law.mass (n, z)) =
    if n ∈ probe N Q s then (1 : ℝ) / (probe N Q s).card else 0
  poisson_marginal : ∀ z, (∑' n, law.mass (n, z)) =
    ∏ t : ↥T, PaperParameter.poissonMass (mean P) (z t)
  error : law.eventMass (fun nz => fullCount T P nz.1 ≠ nz.2) ≤ 4 / xi ^ 4

/-- A pure, lossless coordinate transformation of an existing coupling;
this theorem uses no arithmetic sieve input. -/
theorem integer_coupling_of_nat_coupling
    (N xi : ℝ) (Q : ℕ) (T : Finset ℤ) (P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) (hP : ∀ p ∈ P, p.Prime)
    (C : CountCoupling N xi Q (natShifts T P) P s) :
    Nonempty (IntegerModelCoupling N xi Q T P s) := by
  let e := shiftEquiv T P hP
  let f : (↥(natShifts T P) → ℕ) → (↥T → ℕ) := fun v t => v (e t)
  let L := C.law.image (fun vz => (f vz.1, f vz.2))
  let p := (uniformFinsetLaw (probe N Q s) hS).image (fullCount T P)
  let q := productLaw (fun _ : ↥T => poissonDistribution (mean P) (mean_nonneg P))
  have hlinks : C.law.image Prod.fst =
      arithmeticCountLaw N Q (natShifts T P) P s hS := by
    apply ext_mass
    intro v
    rw [image_fst_mass, arithmetic_count_law_mass]
    exact C.arith_marginal v
  have hrechts : C.law.image Prod.snd = poissonLaw (natShifts T P) P := by
    apply ext_mass
    intro z
    rw [image_snd_mass, poisson_law_mass]
    exact C.poisson_marginal z
  have hLlinks : L.image Prod.fst = p := by
    calc
      _ = (C.law.image Prod.fst).image f := by
        simp only [L, image_composition]
      _ = (arithmeticCountLaw N Q (natShifts T P) P s hS).image f := by
        rw [hlinks]
      _ = p := by
        unfold arithmeticCountLaw p
        rw [image_composition]
        congr 1
        funext n t
        exact (full_count_eq_nat_count T P hP n t).symm
  have hLrechts : L.image Prod.snd = q := by
    calc
      _ = (C.law.image Prod.snd).image f := by
        simp only [L, image_composition]
      _ = (poissonLaw (natShifts T P) P).image f := by rw [hrechts]
      _ = q := by
        unfold poissonLaw
        rw [← product_law_nat_eq]
        exact product_law_image_reindexing _ e
  have hLfehler : L.eventMass (fun vz => vz.1 ≠ vz.2) ≤ 4 / xi ^ 4 := by
    calc
      _ ≤ C.law.eventMass (fun vz => vz.1 ≠ vz.2) := by
        dsimp only [L]
        rw [event_mass_image]
        apply event_mass_mono
        intro vz hne heq
        exact hne (congrArg f heq)
      _ ≤ _ := by
        rw [vector_discrepancy_mass]
        convert C.error using 1
        apply tsum_congr
        intro vz
        by_cases h : ∃ t, vz.1 t ≠ vz.2 t <;> simp [h]
  have hFaser : ∀ v : ↥T → ℕ, (∑' z, L.mass (v, z)) =
      (fiberCount (probe N Q s) (fullCount T P) v : ℝ) / (probe N Q s).card := by
    intro v
    rw [← image_fst_mass, hLlinks]
    exact uniform_finset_law_image_mass (probe N Q s) hS (fullCount T P) v
  let H := uniformFiberLift (probe N Q s) hS (fullCount T P) L hFaser
  refine ⟨{
    law := H.law
    arith_marginal := H.firstMarginalDistribution
    poisson_marginal := ?_
    error := ?_ }⟩
  · intro z
    rw [H.second_marginal_distribution, ← image_snd_mass, hLrechts]
    rfl
  · rw [H.discrepancy_equal]
    exact hLfehler

/-- The full single-color paper statement follows from the unchanged natural
interface. The thresholds are increased to `N≥4` only for nonemptiness
of the source; the signs and sizes of individual shifts incur no cost. -/
theorem integer_model_lemma26_of_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
      ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
        ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
          ∀ (T : Finset ℤ) (P : Finset ℕ), (T.card : ℝ) ≤ xi ^ 3 →
            (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) →
            (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
              (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
            ∀ s : Fin Q, Nonempty (IntegerModelCoupling N xi Q T P s) := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hM⟩ := hModell
  refine ⟨max N₀ 4, xi₀, hN₀.trans (le_max_left _ _), hxi₀, ?_⟩
  intro N xi hN hxi hupper Q hQ hQN T P hT hdiam hP s
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hS : (probe N Q s).Nonempty :=
    initial_class_nonempty hQ
      (two_mul_modulus_le_of_eighth ((le_max_right _ _).trans hN) hQN)
  obtain ⟨C⟩ := hM N xi ((le_max_left _ _).trans hN) hxi hupper Q hQ hQN
    (natShifts T P) P (by simpa only [nat_shifts_card T P hPprime] using hT)
    (nat_shifts_diameter T P hPprime hdiam) hP s
  exact integer_coupling_of_nat_coupling N xi Q T P s hS hPprime C

/-- Two distinct integer shifts `0,b`; the theorem treats both signs
with the same residue class, mean and error. -/
theorem two_shifts_model_of_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform) :
    ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
      ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
        ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
          ∀ P : Finset ℕ,
            (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
              (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
            ∀ b : ℤ, b ≠ 0 → |(b : ℝ)| < xi ^ 12 →
              ∀ s : Fin Q,
                Nonempty (IntegerModelCoupling N xi Q ({0, b} : Finset ℤ) P s) := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hM⟩ := integer_model_lemma26_of_uniform hModell
  refine ⟨N₀, xi₀, hN₀, hxi₀, ?_⟩
  intro N xi hN hxi hupper Q hQ hQN P hP b hb hbabs s
  have hxi2 : 2 ≤ xi := hxi₀.trans hxi
  have hxi0 : 0 < xi := by linarith
  have hT : (({0, b} : Finset ℤ).card : ℝ) ≤ xi ^ 3 := by
    have hcard : ({0, b} : Finset ℤ).card = 2 := by simp [Ne.symm hb]
    rw [hcard]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hxi2 3
    norm_num at hp ⊢
    linarith
  have hdiam : ∀ t ∈ ({0, b} : Finset ℤ), ∀ u ∈ ({0, b} : Finset ℤ),
      |(t : ℝ) - u| < xi ^ 12 := by
    intro t ht u hu
    simp only [mem_insert, mem_singleton] at ht hu
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · simpa using pow_pos hxi0 12
    · simpa using hbabs
    · simpa using hbabs
    · simpa using pow_pos hxi0 12
  exact hM N xi hN hxi hupper Q hQ hQN {0, b} P hT hdiam hP s

#print axioms prime_dvd_shift_shift
#print axioms nat_shifts_card
#print axioms nat_shifts_diameter
#print axioms nat_shift_divisible_iff
#print axioms full_count_eq_nat_count
#print axioms integer_coupling_of_nat_coupling
#print axioms integer_model_lemma26_of_uniform
#print axioms two_shifts_model_of_uniform

end LambertDigits.Sieve
