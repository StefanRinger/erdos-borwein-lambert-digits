import LambertDigits.Primes.Shifted.Definitions

/-! # Natural and real scales in the multiples estimates

The counting sets are unchanged by taking floors. A factor depending
only on the rate exponent converts the natural-prefix bound into its
printed real-scale form.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:rate-to-moment`: the exact real-scale count.
-/
def realMultiplesCount (S : Set ℕ) (x y : ℝ) : ℕ :=
  multiplesCount S ⌊x⌋₊ ⌊y⌋₊

/-- `lem:rate-to-moment`: the multiples bound on the
literal real scales x≥y≥3 used in the paper.
-/
def HasRealMultiplesRate (S : Set ℕ) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 3 ≤ y → y ≤ x →
    (realMultiplesCount S x y : ℝ) ≤ C*x*(Real.log y)^(-c)

/-- `lem:rate-to-moment`: below the cutoff the multiples
count is identically zero.
-/
theorem multiplesCount_eq_zero_of_le (S : Set ℕ) {X Y : ℕ} (hXY : X ≤ Y) :
    multiplesCount S X Y = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro n hn hex
  obtain ⟨a, ha, hYa, han⟩ := hex
  have hna := Nat.le_of_dvd (mem_Icc.mp hn).1 han
  have hnX := (mem_Icc.mp hn).2
  omega

/-- `lem:rate-to-moment`: the real-scale hypothesis
implies the uniform natural-prefix hypothesis.
-/
theorem HasRealMultiplesRate.to_nat {S : Set ℕ} {c : ℝ}
    (hS : HasRealMultiplesRate S c) : HasMultiplesRate S c := by
  obtain ⟨C, hC, hbound⟩ := hS
  refine ⟨C, hC, ?_⟩
  intro X Y hY
  by_cases hXY : Y ≤ X
  · simpa only [realMultiplesCount, Nat.floor_natCast] using
      hbound X Y (by exact_mod_cast hY) (by exact_mod_cast hXY)
  · rw [multiplesCount_eq_zero_of_le S (by omega), Nat.cast_zero]
    have hlog : 0 ≤ Real.log (Y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
    positivity

/-- `lem:ew`: above three, taking the natural floor
loses at most a factor two in the logarithm.
-/
theorem log_floor_lower {y : ℝ} (hy : 3 ≤ y) :
    3 ≤ ⌊y⌋₊ ∧ Real.log y / 2 ≤ Real.log (⌊y⌋₊ : ℝ) := by
  have hn : 3 ≤ ⌊y⌋₊ := Nat.le_floor hy
  have hnr : (3 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hn
  have hfloor := Nat.lt_floor_add_one y
  have hsq : y ≤ (⌊y⌋₊ : ℝ)^2 := by nlinarith
  have hypos : 0 < y := by linarith
  have hlog := Real.log_le_log hypos hsq
  rw [Real.log_pow] at hlog
  norm_num at hlog
  exact ⟨hn, by linarith⟩

/-- `lem:rate-to-moment`: natural scales give the printed
real scales with only a constant factor depending on the exponent.
-/
theorem HasMultiplesRate.to_real {S : Set ℕ} {c : ℝ}
    (hc : 0 < c) (hS : HasMultiplesRate S c) : HasRealMultiplesRate S c := by
  obtain ⟨C, hC, hbound⟩ := hS
  refine ⟨C*(2 : ℝ)^c, by positivity, ?_⟩
  intro x y hy hyx
  obtain ⟨hY, hlog⟩ := log_floor_lower hy
  have hx : 0 ≤ x := by linarith
  have hylog : 0 < Real.log y := Real.log_pos (by linarith)
  have hYlog : 0 ≤ Real.log (⌊y⌋₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ⌊y⌋₊))
  have hp : (Real.log (⌊y⌋₊ : ℝ))^(-c) ≤
      (2 : ℝ)^c*(Real.log y)^(-c) := by
    calc
      _ ≤ (Real.log y / 2)^(-c) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlog (by linarith)
      _ = _ := by
        rw [Real.div_rpow hylog.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]
  calc
    (realMultiplesCount S x y : ℝ) ≤
        C*(⌊x⌋₊ : ℝ)*(Real.log (⌊y⌋₊ : ℝ))^(-c) := hbound _ _ hY
    _ ≤ C*x*(Real.log (⌊y⌋₊ : ℝ))^(-c) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le hx) hC.le)
        (Real.rpow_nonneg hYlog _)
    _ ≤ C*x*((2 : ℝ)^c*(Real.log y)^(-c)) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le hx)
    _ = _ := by ring

/-- `lem:rate-to-moment`: the natural and real counting
interfaces are equivalent for every positive rate exponent.
-/
theorem hasMultiplesRate_iff_real {S : Set ℕ} {c : ℝ} (hc : 0 < c) :
    HasMultiplesRate S c ↔ HasRealMultiplesRate S c :=
  ⟨HasMultiplesRate.to_real hc, HasRealMultiplesRate.to_nat⟩

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.multiplesCount_eq_zero_of_le
#print axioms LambertDigits.Primes.Shifted.HasRealMultiplesRate.to_nat
#print axioms LambertDigits.Primes.Shifted.log_floor_lower
#print axioms LambertDigits.Primes.Shifted.HasMultiplesRate.to_real
#print axioms LambertDigits.Primes.Shifted.hasMultiplesRate_iff_real
