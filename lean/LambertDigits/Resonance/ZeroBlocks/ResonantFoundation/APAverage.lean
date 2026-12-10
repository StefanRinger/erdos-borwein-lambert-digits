import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ArithmeticSieve
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Exact arithmetic-progression averaging and its boundary error

The sample is literally (N,2N] in the natural numbers. Its residue classes
are disjoint and exhaustive. Uniform residue averaging differs from actual
class-size-weighted averaging by at most Q/N for a [0,1]-valued function.
No equidistribution assumption is used for this elementary boundary step.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def apClass (N Q a : ℕ) : Finset ℕ :=
  (Ioc N (2 * N)).filter (fun n => Nat.ModEq Q n a)

noncomputable def apMean (N Q a : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ apClass N Q a, f n) / (apClass N Q a).card

noncomputable def dyadicMean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Ioc N (2 * N), f n) / N

theorem apClass_card_error {N Q a : ℕ} (hQ : 0 < Q) :
    |((apClass N Q a).card : ℝ) - (N : ℝ) / Q| < 1 := by
  let u : ℚ := ((2 * N : ℕ) - (a : ℚ)) / Q
  let v : ℚ := ((N : ℚ) - a) / Q
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hnv : v ≤ u := by
    apply div_le_div_of_nonneg_right _ hQq.le
    push_cast
    linarith [show (0 : ℚ) ≤ N from Nat.cast_nonneg N]
  have hfloor : ⌊v⌋ ≤ ⌊u⌋ := Int.floor_mono hnv
  have hcount : ((apClass N Q a).card : ℤ) = ⌊u⌋ - ⌊v⌋ := by
    have h := Nat.Ioc_filter_modEq_card N (2 * N) hQ a
    change ((apClass N Q a).card : ℤ) = max (⌊u⌋ - ⌊v⌋) 0 at h
    rwa [max_eq_left (sub_nonneg.mpr hfloor)] at h
  have hc : ((apClass N Q a).card : ℚ) = (⌊u⌋ : ℚ) - (⌊v⌋ : ℚ) := by
    exact_mod_cast hcount
  have huv : u - v = (N : ℚ) / Q := by
    dsimp [u, v]
    push_cast
    ring
  have hu0 := Int.floor_le u
  have hu1 := Int.lt_floor_add_one u
  have hv0 := Int.floor_le v
  have hv1 := Int.lt_floor_add_one v
  have hrat : |((apClass N Q a).card : ℚ) - (N : ℚ) / Q| < 1 := by
    rw [hc, ← huv]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcast : ((|((apClass N Q a).card : ℚ) - (N : ℚ) / Q| : ℚ) : ℝ) < (1 : ℚ) :=
    Rat.cast_lt.mpr hrat
  simpa using hcast

theorem apClass_nonempty {N Q a : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N) :
    (apClass N Q a).Nonempty := by
  have h := apClass_card_error (N := N) (a := a) hQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : 2 * (Q : ℝ) ≤ N := by exact_mod_cast hN
  have hratio : (2 : ℝ) ≤ (N : ℝ) / Q := (le_div_iff₀ hQr).mpr hNr
  have hc : 0 < ((apClass N Q a).card : ℝ) := by
    have hlo := (abs_lt.mp h).1
    linarith
  exact card_pos.mp (by exact_mod_cast hc)

theorem sum_apClasses {N Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℝ) :
    (∑ a ∈ range Q, ∑ n ∈ apClass N Q a, f n) =
      ∑ n ∈ Ioc N (2 * N), f n := by
  calc
    _ = ∑ a ∈ range Q, ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % Q = a), f n := by
      apply sum_congr rfl
      intro a ha
      congr 1
      ext n
      simp only [apClass, mem_filter, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ha)]
    _ = _ := sum_fiberwise_of_maps_to
      (fun n _hn => mem_range.mpr (Nat.mod_lt n hQ)) f

theorem card_mul_apMean (N Q a : ℕ) (f : ℕ → ℝ) :
    ((apClass N Q a).card : ℝ) * apMean N Q a f = ∑ n ∈ apClass N Q a, f n := by
  by_cases h : (apClass N Q a).card = 0
  · have he := card_eq_zero.mp h
    simp [apMean, he]
  · have hc : ((apClass N Q a).card : ℝ) ≠ 0 := by exact_mod_cast h
    unfold apMean
    exact mul_div_cancel₀ _ hc

theorem dyadicMean_eq_weighted_classes {N Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℝ) :
    dyadicMean N f =
      ∑ a ∈ range Q, (((apClass N Q a).card : ℝ) / N) * apMean N Q a f := by
  unfold dyadicMean
  rw [← sum_apClasses hQ f, sum_div]
  apply sum_congr rfl
  intro a ha
  rw [← card_mul_apMean N Q a f]
  ring

theorem apMean_nonneg {N Q a : ℕ} {f : ℕ → ℝ}
    (hf : ∀ n ∈ Ioc N (2 * N), 0 ≤ f n) : 0 ≤ apMean N Q a f := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun n hn => hf n (mem_filter.mp hn).1

theorem apMean_le_one {N Q a : ℕ} {f : ℕ → ℝ}
    (hf : ∀ n ∈ Ioc N (2 * N), f n ≤ 1) : apMean N Q a f ≤ 1 := by
  by_cases h : (apClass N Q a).card = 0
  · simp [apMean, h]
  · have hc : (0 : ℝ) < (apClass N Q a).card := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ ∑ _n ∈ apClass N Q a, (1 : ℝ) :=
        sum_le_sum fun n hn => hf n (mem_filter.mp hn).1
      _ = _ := by simp

theorem apClass_weight_error {N Q a : ℕ} (hN : 0 < N) (hQ : 0 < Q) :
    |((apClass N Q a).card : ℝ) / N - 1 / (Q : ℝ)| ≤ 1 / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have heq : ((apClass N Q a).card : ℝ) / N - 1 / (Q : ℝ) =
      (((apClass N Q a).card : ℝ) - (N : ℝ) / Q) / N := by
    field_simp
  rw [heq, abs_div, abs_of_pos hNr]
  exact div_le_div_of_nonneg_right (apClass_card_error hQ).le hNr.le

/-- Uniform averaging over residues has the explicit Q/N boundary cost. -/
theorem weighted_ap_classes_close_uniform {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (F : ℕ → ℝ) {A : ℝ} (_hA : 0 ≤ A) (hF : ∀ a ∈ range Q, |F a| ≤ A) :
    |(∑ a ∈ range Q, (((apClass N Q a).card : ℝ) / N) * F a) -
        (1 / (Q : ℝ)) * (∑ a ∈ range Q, F a)| ≤ (Q : ℝ) * A / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have heq : (∑ a ∈ range Q, (((apClass N Q a).card : ℝ) / N) * F a) -
      (1 / (Q : ℝ)) * (∑ a ∈ range Q, F a) =
      ∑ a ∈ range Q, ((((apClass N Q a).card : ℝ) / N) - 1 / (Q : ℝ)) * F a := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    ring
  rw [heq]
  calc
    _ ≤ ∑ a ∈ range Q, |((((apClass N Q a).card : ℝ) / N) - 1 / (Q : ℝ)) * F a| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ range Q, (1 / (N : ℝ)) * A := by
      apply sum_le_sum
      intro a ha
      rw [abs_mul]
      exact mul_le_mul (apClass_weight_error hN hQ) (hF a ha) (abs_nonneg _) (by positivity)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

theorem dyadicMean_close_uniform_apMean {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (f : ℕ → ℝ) (hf0 : ∀ n ∈ Ioc N (2 * N), 0 ≤ f n)
    (hf1 : ∀ n ∈ Ioc N (2 * N), f n ≤ 1) :
    |dyadicMean N f - (1 / (Q : ℝ)) * (∑ a ∈ range Q, apMean N Q a f)| ≤
      (Q : ℝ) / N := by
  rw [dyadicMean_eq_weighted_classes hQ]
  have h := weighted_ap_classes_close_uniform hN hQ (fun a => apMean N Q a f)
    (A := 1) (by norm_num) (fun a ha => by
      rw [abs_of_nonneg (apMean_nonneg hf0)]
      exact apMean_le_one hf1)
  simpa only [mul_one] using h

/-- A raw sieve data set on the literal AP, with actual uniform weights. -/
noncomputable def apSieveData (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J P : Finset ℕ) (F : ℕ → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, Nat.Prime p) (hF : ∀ j ∈ J, ∀ d ∈ F j, d ⊆ P)
    (hsep : ∀ p ∈ P, ∀ i ∈ J, ∀ j ∈ J, max i j - min i j < p) :
    ArithmeticSieveData where
  sample := apClass N Q a
  weight := fun _ => 1 / ((apClass N Q a).card : ℝ)
  shifts := J
  primes := P
  family := F
  weight_nonneg := fun _ _ => by positivity
  weight_sum := by
    have hc : ((apClass N Q a).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (apClass_nonempty hQ hN)).ne'
    simp only [sum_const, nsmul_eq_mul, mul_one_div_cancel hc]
  prime_mem := hP
  family_subset := hF
  separated := hsep

theorem apSieveData_mean (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J P : Finset ℕ) (F : ℕ → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, Nat.Prime p) (hF : ∀ j ∈ J, ∀ d ∈ F j, d ⊆ P)
    (hsep : ∀ p ∈ P, ∀ i ∈ J, ∀ j ∈ J, max i j - min i j < p)
    (f : ℕ → ℝ) :
    let S := apSieveData N Q a hQ hN J P F hP hF hsep
    (∑ n ∈ S.sample, S.weight n * f n) = apMean N Q a f := by
  dsimp only [apSieveData, apMean]
  rw [sum_div]
  apply sum_congr rfl
  intro n hn
  ring

theorem apMean_indicator (N Q a : ℕ) (p : ℕ → Prop) :
    apMean N Q a (fun n => if p n then 1 else 0) =
      (((apClass N Q a).filter p).card : ℝ) / (apClass N Q a).card := by
  simp only [apMean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem dyadicMean_indicator (N : ℕ) (p : ℕ → Prop) :
    dyadicMean N (fun n => if p n then 1 else 0) =
      (((Ioc N (2 * N)).filter p).card : ℝ) / N := by
  simp only [dyadicMean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- The actual fraction of a literal pattern in a literal arithmetic class. -/
theorem apSieveData_patternMass (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J P : Finset ℕ) (F : ℕ → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, Nat.Prime p) (hF : ∀ j ∈ J, ∀ d ∈ F j, d ⊆ P)
    (hsep : ∀ p ∈ P, ∀ i ∈ J, ∀ j ∈ J, max i j - min i j < p)
    (u : Finset ℕ) (d : u → Finset ℕ) :
    let S := apSieveData N Q a hQ hN J P F hP hF hsep
    patternMass S.sample S.weight (fun n (j : u) => S.core n j) d =
      (((apClass N Q a).filter (fun n => ∀ j : u, exactCore P (n + j) = some (d j))).card : ℝ) /
        (apClass N Q a).card := by
  dsimp only [patternMass, apSieveData, ArithmeticSieveData.core]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- Conditional lower bounds are averaged using the actual finite classes,
and the explicitly proved boundary discrepancy is paid once. -/
theorem dyadic_event_lower_from_classes {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (p : ℕ → Prop) (lower : ℕ → ℝ)
    (hlower : ∀ a ∈ range Q,
      lower a ≤ apMean N Q a (fun n => if p n then 1 else 0)) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, lower a) - (Q : ℝ) / N ≤
      (((Ioc N (2 * N)).filter p).card : ℝ) / N := by
  have hclose := dyadicMean_close_uniform_apMean hN hQ
    (fun n => if p n then 1 else 0)
    (fun n hn => by split <;> norm_num) (fun n hn => by split <;> norm_num)
  have hs := mul_le_mul_of_nonneg_left (sum_le_sum hlower)
    (by positivity : 0 ≤ 1 / (Q : ℝ))
  have he := (abs_le.mp hclose).1
  rw [dyadicMean_indicator] at he
  linarith

end LambertDigits.Digits.Foundation.Resonant
