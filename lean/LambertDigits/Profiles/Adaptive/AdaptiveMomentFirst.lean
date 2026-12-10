import LambertDigits.Profiles.Adaptive.MomentTransport
import LambertDigits.Profiles.Adaptive.RemainderDecomposition
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.MertensBounds

/-! # First arithmetic moments under actual point-mass bounds

These copies of the profile-independent first-moment lemmas
use the previously proved absolute excess constant.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the exact excess identity for either arithmetic count.
-/
theorem factorCountEqDistinctAddExcess (n : ℕ) :
    ArithmeticFunction.cardFactors n = ArithmeticFunction.cardDistinctFactors n + omegaExcess n := by
  have h := distinctFactorsLeFactors n
  unfold omegaExcess
  omega

/-- Paper: prop:positive (Proposition F.32), the actual first arithmetic count moment.
-/
theorem primeSubsetAllEqDistinctCount {n X : ℕ}
    (hn : n ≠ 0) (hnX : n ≤ X) :
    primeSubsetCount (Nat.primesLE X) (n : ℤ) =
      (ArithmeticFunction.cardDistinctFactors n : ℝ) := by
  have hset : (Nat.primesLE X).filter (fun p : ℕ => (p : ℤ) ∣ (n : ℤ)) = n.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpX, hpd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primesLE.mp hpX).2, by exact_mod_cast hpd, hn⟩
    · intro hp
      obtain ⟨hpp, hpd, _hn⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpd).trans hnX, hpp⟩,
          by exact_mod_cast hpd⟩
  rw [primeSubsetCountEqCardFilter, hset, LambertDigits.Foundations.Entropy.omega_eq_prime_divisor_card]

/-- Paper: prop:positive (Proposition F.32), the actual first arithmetic count moment.
-/
theorem totalFactorCountUniformMeanBound (X : ℕ) (hX : 0 < X) :
    (intervalSample 1 ((X : ℤ) + 1) (by omega)).mean
      (fun k => (ArithmeticFunction.cardFactors k.natAbs : ℝ)) ≤
        primeReciprocalMass (X : ℝ) + 1 + (16 * Real.exp 9) := by
  let S := intervalSample 1 ((X : ℤ) + 1) (by omega)
  have hcard : ((Nat.primesLE X).card : ℝ) ≤ X := by
    have hsub : Nat.primesLE X ⊆ Icc 1 X := by
      intro p hp
      have h := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨h.2.one_lt.le, h.1⟩
    have hc : (Nat.primesLE X).card ≤ X := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
    exact_mod_cast hc
  have hmean := primeSubsetCountUniformMean (Nat.primesLE X)
    (fun p hp => (Nat.mem_primesLE.mp hp).2) X hX hcard
  have hωeq : S.mean (fun k => (ArithmeticFunction.cardDistinctFactors k.natAbs : ℝ)) =
      S.mean (primeSubsetCount (Nat.primesLE X)) := by
    apply S.mean_congr
    intro k hk
    change k ∈ Ico (1 : ℤ) ((X : ℤ) + 1) at hk
    have hk' := mem_Ico.mp hk
    have hk0 : 0 < k := by omega
    have hcast : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0.le
    have hkX : k.natAbs ≤ X := by
      have hz : (k.natAbs : ℤ) ≤ (X : ℤ) := by omega
      exact_mod_cast hz
    simpa only [hcast] using
      (primeSubsetAllEqDistinctCount (Int.natAbs_ne_zero.mpr hk0.ne') hkX).symm
  have hσ : primeSubsetMass (Nat.primesLE X) = primeReciprocalMass (X : ℝ) := by
    rw [primeReciprocalMass_eq_sum]
    simp only [Nat.floor_natCast, primeSubsetMass]
  have hω : S.mean (fun k => (ArithmeticFunction.cardDistinctFactors k.natAbs : ℝ)) ≤
      primeReciprocalMass (X : ℝ) + 1 := by
    rw [hωeq]
    simpa only [hσ] using hmean
  have hexzess : S.mean (fun k => (omegaExcess k.natAbs : ℝ)) ≤ (16 * Real.exp 9) := by
    calc
      _ ≤ S.mean (fun k => (omegaExcess k.natAbs : ℝ) ^ 2) := by
        apply S.mean_mono
        intro k _hk
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (omegaExcess k.natAbs)
      _ ≤ (16 * Real.exp 9) := omegaExcessIntervalSecondMoment X hX
  have hdecomp : S.mean (fun k => (ArithmeticFunction.cardFactors k.natAbs : ℝ)) =
      S.mean (fun k => (ArithmeticFunction.cardDistinctFactors k.natAbs : ℝ)) +
        S.mean (fun k => (omegaExcess k.natAbs : ℝ)) := by
    rw [← S.mean_add]
    apply S.mean_congr
    intro k _hk
    exact_mod_cast factorCountEqDistinctAddExcess k.natAbs
  change S.mean (fun k => (ArithmeticFunction.cardFactors k.natAbs : ℝ)) ≤ _
  rw [hdecomp]
  exact add_le_add hω hexzess

/-- Paper: prop:positive (Proposition F.32), the actual first arithmetic count moment.
-/
theorem countPairFirstMomentUnderPointMasses
    {ι : Type*} (S : Sample ι) (m : ι → ℤ)
    {f : ℕ → ℕ} (hf : IsFactorCount f) (Z : ι → ℕ)
    (X : ℕ) (hX : 0 < X) (A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ i ∈ S.s, m i ∈ Ico (1 : ℤ) ((X : ℤ) + 1))
    (hmass : ∀ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1), S.law m k ≤ A / (X : ℝ))
    (hZ : ∀ i ∈ S.s, Z i ≤ f (m i).natAbs) :
    S.mean (fun i => (f (m i).natAbs : ℝ) + (Z i : ℝ)) ≤
      2 * A * (primeReciprocalMass (X : ℝ) + 1 + (16 * Real.exp 9)) := by
  have hΩ := (meanUnderPointMasses S m X hX A hA hm hmass
    (fun k => (ArithmeticFunction.cardFactors k.natAbs : ℝ))
    (fun k _ => Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (totalFactorCountUniformMeanBound X hX) hA)
  have hfΩ (n : ℕ) : f n ≤ ArithmeticFunction.cardFactors n := by
    rcases hf with rfl | rfl
    · exact distinctFactorsLeFactors n
    · exact le_rfl
  calc
    _ ≤ S.mean (fun i => 2 * (ArithmeticFunction.cardFactors (m i).natAbs : ℝ)) := by
      apply S.mean_mono
      intro i hi
      have hz := hZ i hi
      have hf := hfΩ (m i).natAbs
      have hnat : f (m i).natAbs + Z i ≤ 2 * ArithmeticFunction.cardFactors (m i).natAbs := by
        omega
      exact_mod_cast hnat
    _ = 2 * S.mean (fun i => (ArithmeticFunction.cardFactors (m i).natAbs : ℝ)) :=
      S.mean_const_mul _ _
    _ ≤ 2 * (A * (primeReciprocalMass (X : ℝ) + 1 + (16 * Real.exp 9))) :=
      mul_le_mul_of_nonneg_left hΩ (by norm_num)
    _ = _ := by ring

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.totalFactorCountUniformMeanBound
#print axioms LambertDigits.Profiles.Adaptive.countPairFirstMomentUnderPointMasses
