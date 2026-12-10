import LambertDigits.Pisot.Transfer.ActiveRemainder
import LambertDigits.Pisot.Transfer.ActiveModelRates

/-! # The logarithmic remainder budget on the actual active scales -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- The full prime window; inactive primes have zero weight automatically. -/
def activeFullWindow (f : ℕ → ℤ) (Y : ℝ) : Finset ℕ :=
  (⌊activeWindowUpper f Y⌋₊).primesLE.filter
    (fun p : ℕ => activeWindowLower f Y < (p : ℝ))

def activeRemainderX (f : ℕ → ℤ) (Y : ℝ) : ℕ := ⌈3 * activeN f Y⌉₊

theorem active_shifts_zero_mem (f : ℕ → ℤ) (c Y : ℝ) :
    (0 : ℤ) ∈ activeShifts f c Y := by
  simp only [activeShifts, mem_Icc, neg_nonpos]
  constructor <;> positivity

theorem sqrt_ceil_three_le_two_sqrt {N : ℝ} (hN : 1 ≤ N) :
    (Nat.sqrt ⌈3 * N⌉₊ : ℝ) ≤ 2 * Real.sqrt N := by
  have hN0 : 0 ≤ N := by linarith
  have hs : (Nat.sqrt ⌈3 * N⌉₊ : ℝ) ^ (2 : ℕ) ≤ (⌈3 * N⌉₊ : ℝ) := by
    exact_mod_cast Nat.sqrt_le' ⌈3 * N⌉₊
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * N)
  have hr := Real.sq_sqrt hN0
  have hroot := Real.sqrt_nonneg N
  have hnat : (0 : ℝ) ≤ Nat.sqrt ⌈3 * N⌉₊ := Nat.cast_nonneg _
  nlinarith

theorem sqrt_ceil_three_le_self {N : ℝ} (hN : 4 ≤ N) :
    (Nat.sqrt ⌈3 * N⌉₊ : ℝ) ≤ N := by
  have hs := sqrt_ceil_three_le_two_sqrt (by linarith : 1 ≤ N)
  have hr := Real.sq_sqrt (by linarith : 0 ≤ N)
  have hroot := Real.sqrt_nonneg N
  have hroot2 : 2 ≤ Real.sqrt N := by nlinarith
  nlinarith

/-- The true real AP normalization absorbs the square-root count error. -/
theorem real_probe_sqrt_error_le_one {N : ℝ} {Q : ℕ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (hsmall : 8 * (Q : ℝ) ≤ Real.sqrt N) (s : Fin Q) :
    2 * (Nat.sqrt ⌈3 * N⌉₊ : ℝ) / (probe N Q s).card ≤ 1 := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN0 : 0 ≤ N := by linarith
  have hroot := Real.sqrt_nonneg N
  have hroot1 : 1 ≤ Real.sqrt N := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hrootN : Real.sqrt N ≤ N := Real.sqrt_le_self_iff.mpr (Or.inr hN)
  have hQN : (Q : ℝ) ≤ N := by linarith
  have hc : (0 : ℝ) < (probe N Q s).card := by
    exact_mod_cast card_pos.mpr (initial_class_nonempty_sharp N Q s.val hQ hQN)
  have hbase := (abs_lt.mp (sample_card_error_sharp N Q s hN0 hQ)).1
  have hmult := mul_le_mul_of_nonneg_right hsmall hroot
  rw [Real.mul_self_sqrt hN0] at hmult
  have hratio : 8 * Real.sqrt N ≤ N / Q := by
    apply (le_div_iff₀ hQr).mpr
    nlinarith
  have hs := sqrt_ceil_three_le_two_sqrt hN
  apply (div_le_one hc).mpr
  linarith

/-- If the cutoff is above sqrt(X), the upper omitted range is empty.
This adapter removes an unnecessary ordering condition from the remainder bound. -/
theorem remainder_reciprocal_mass_without_cut_order (D X : ℕ) (inside : Finset ℕ)
    {R u lower : ℝ} (hR : 1 < R) (hu : 1 ≤ u) (hlower : 2 ≤ lower)
    (hcut : 2 ≤ R ^ (1 / u)) (hrootR : (Nat.sqrt X : ℝ) ≤ R)
    (hwindow : ∀ p : ℕ, p.Prime → p ≤ X → lower < (p : ℝ) →
      (p : ℝ) ≤ R ^ (1 / u) → p ∈ inside) :
    (∑ p ∈ (LambertDigits.Foundations.Entropy.Remainder.outsideTo D inside X).filter
      (fun p => p ≤ Nat.sqrt X), 1 / (p : ℝ)) ≤
      Real.log (Real.log lower) + Real.log u + 3 * LambertDigits.Foundations.Entropy.Remainder.mertensRemainderConstant := by
  by_cases hord : R ^ (1 / u) ≤ (Nat.sqrt X : ℝ)
  · exact LambertDigits.Foundations.Entropy.Remainder.remainder_reciprocal_mass_bound D X inside hR
      (by linarith) hlower hcut hord hrootR hwindow
  · have hsub : (LambertDigits.Foundations.Entropy.Remainder.outsideTo D inside X).filter
        (fun p => p ≤ Nat.sqrt X) ⊆ (⌊lower⌋₊).primesLE := by
      intro p hp
      obtain ⟨hpO, hproot⟩ := mem_filter.mp hp
      obtain ⟨hpX, hpP, _hpD, hpI⟩ := mem_filter.mp hpO
      have hpX' : p ≤ X := by have h := mem_range.mp hpX; omega
      have hpL : (p : ℝ) ≤ lower := by
        by_contra hnot
        have hpU : (p : ℝ) ≤ R ^ (1 / u) :=
          (by exact_mod_cast hproot : (p : ℝ) ≤ Nat.sqrt X).trans (le_of_not_ge hord)
        exact hpI (hwindow p hpP hpX' (lt_of_not_ge hnot) hpU)
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpL, hpP⟩
    have hsmall : (∑ p ∈ (LambertDigits.Foundations.Entropy.Remainder.outsideTo D inside X).filter
        (fun p => p ≤ Nat.sqrt X), 1 / (p : ℝ)) ≤
        Real.log (Real.log lower) + LambertDigits.Foundations.Entropy.Remainder.mertensRemainderConstant := by
      calc
        _ ≤ ∑ p ∈ (⌊lower⌋₊).primesLE, 1 / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = LambertDigits.Averages.primeReciprocalMass lower :=
          (LambertDigits.Averages.primeReciprocalMass_eq_sum lower).symm
        _ ≤ _ := by
          have h := (abs_le.mp (LambertDigits.Foundations.Entropy.Remainder.mertens_remainder_constant_bound lower hlower)).2
          linarith
    linarith [Real.log_nonneg hu, LambertDigits.Foundations.Entropy.Remainder.mertens_remainder_constant_ge_one]

theorem eventually_active_remainder_arguments {f : ℕ → ℤ} {c : ℝ}
    (hc : 0 < c) (hdiv : LambertDigits.Pisot.Geometry.ActivePrimeDivergence f) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)),
      ∀ t ∈ activeShifts f c Y, ∀ n ∈ probe (activeN f Y)
        (LambertDigits.Foundations.Entropy.frameworkModulus (activeD f Y)) s,
        0 < (n : ℤ) + t ∧ Int.toNat ((n : ℤ) + t) ≤ activeRemainderX f Y := by
  filter_upwards [eventually_active_shifts_diameter hc hdiv,
    eventually_active_window_ge_lower hdiv, eventually_active_window_upper_le_y hdiv,
    eventually_gt_atTop (0 : ℝ)] with Y hdiam hLU hUY hY s t ht n hn
  have hN0 := active_n_pos f hY
  have htN : |(t : ℝ)| < activeN f Y := by
    have hd := hdiam t ht 0 (active_shifts_zero_mem f c Y)
    simp only [Int.cast_zero, sub_zero] at hd
    exact hd.trans_le (hLU.trans (hUY.trans (y_le_active_n f hY.le)))
  have hnlo : activeN f Y < (n : ℝ) := LambertDigits.Sieve.sample_source_gt_scale hn
  have hnhi : (n : ℝ) ≤ 2 * activeN f Y := by
    have hnat := (mem_Ioc.mp (mem_filter.mp hn).1).2
    have hcast : (n : ℝ) ≤ (⌊2 * activeN f Y⌋₊ : ℝ) := by exact_mod_cast hnat
    exact hcast.trans (Nat.floor_le (by positivity : 0 ≤ 2 * activeN f Y))
  have hz0 : (0 : ℝ) < (n : ℝ) + (t : ℝ) := by linarith [(abs_lt.mp htN).1]
  have hz3 : (n : ℝ) + (t : ℝ) ≤ 3 * activeN f Y := by linarith [(abs_lt.mp htN).2]
  have hz0int : (0 : ℤ) < (n : ℤ) + t := by exact_mod_cast hz0
  refine ⟨hz0int, ?_⟩
  have heq : (Int.toNat ((n : ℤ) + t) : ℝ) = (n : ℝ) + (t : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hz0int.le
  have hbound : (Int.toNat ((n : ℤ) + t) : ℝ) ≤ (activeRemainderX f Y : ℝ) := by
    rw [heq]
    exact hz3.trans (Nat.le_ceil _)
  exact_mod_cast hbound

end LambertDigits.Pisot.Transfer
