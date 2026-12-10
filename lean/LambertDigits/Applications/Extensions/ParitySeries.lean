
import LambertDigits.NumberFields.Quadratic.CorrectionParity
import LambertDigits.NumberFields.Quadratic.CorrectionArithmetic
import LambertDigits.Applications.Extensions.OddDivisorSeries
import LambertDigits.Pisot.Transfer.ThinSupportTorus

/-! # Exact parity decompositions of the convergent quadratic coefficient series -/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.NumberFields.Quadratic

theorem oddDivisorSum_two_mul (n : ℕ) :
    LambertDigits.Pisot.Transfer.oddDivisorSum (2 * n) = LambertDigits.Pisot.Transfer.oddDivisorSum n := by
  simp only [LambertDigits.Pisot.Transfer.oddDivisorSum_eq_card, odd_divisors_two_mul]

theorem oddDivisorSum_eq_tau_of_odd {n : ℕ} (hn : Odd n) :
    LambertDigits.Pisot.Transfer.oddDivisorSum n = (n.divisors.card : ℤ) := by
  have h2 : ¬ 2 ∣ n := fun h2 => (Nat.not_even_iff_odd.mpr hn)
    (even_iff_two_dvd.mpr h2)
  have hh := LambertDigits.Pisot.Transfer.oddDivisorSum_add_even_tau n
  rw [if_neg h2, add_zero] at hh
  exact hh

theorem oddTau_add_even_oddDivisorSum (n : ℕ) :
    oddTau n + LambertDigits.Pisot.Transfer.evenCoefficientLift LambertDigits.Pisot.Transfer.oddDivisorSum n =
      LambertDigits.Pisot.Transfer.oddDivisorSum n := by
  by_cases h2 : 2 ∣ n
  · have hn : ¬ Odd n := Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2)
    rw [oddTau, if_neg hn, LambertDigits.Pisot.Transfer.evenCoefficientLift, if_pos h2, zero_add]
    simpa only [Nat.mul_div_cancel' h2] using (oddDivisorSum_two_mul (n / 2)).symm
  · have hn : Odd n := Nat.not_even_iff_odd.mp (fun he => h2 he.two_dvd)
    rw [oddTau, if_pos hn, LambertDigits.Pisot.Transfer.evenCoefficientLift, if_neg h2, add_zero]
    exact (oddDivisorSum_eq_tau_of_odd hn).symm

theorem oddTau_abs_le (n : ℕ) : |(oddTau n : ℝ)| ≤ (n : ℝ) := by
  unfold oddTau
  split_ifs
  · simp only [Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact_mod_cast Nat.card_divisors_le_self n
  · simp

theorem evenCoefficientLift_oddDivisorSum_abs_le (n : ℕ) :
    |(LambertDigits.Pisot.Transfer.evenCoefficientLift LambertDigits.Pisot.Transfer.oddDivisorSum n : ℝ)| ≤ (n : ℝ) := by
  unfold LambertDigits.Pisot.Transfer.evenCoefficientLift
  split_ifs
  · exact (LambertDigits.Pisot.Transfer.oddDivisorSum_abs_le (n / 2)).trans (by
      exact_mod_cast Nat.div_le_self n 2)
  · simp

theorem hasSum_betaSeries_oddTau {β : ℝ} (hβ : 1 < β) :
    HasSum (fun n : ℕ => (oddTau (n + 1) : ℝ) / β ^ (n + 1))
      (LambertDigits.Pisot.Geometry.betaSeries β oddTau) :=
  LambertDigits.Pisot.Geometry.hasSum_betaSeries_of_linear_bound (C := 1) hβ
    (fun n _ => by simpa only [one_mul] using oddTau_abs_le n)

theorem betaSeries_oddTau_eq_difference {β : ℝ} (hβ : 1 < β) :
    LambertDigits.Pisot.Geometry.betaSeries β oddTau =
      LambertDigits.Pisot.Geometry.betaSeries β LambertDigits.Pisot.Transfer.oddDivisorSum -
        LambertDigits.Pisot.Geometry.betaSeries (β ^ 2) LambertDigits.Pisot.Transfer.oddDivisorSum := by
  have ho := (hasSum_betaSeries_oddTau hβ).summable
  have he := LambertDigits.Pisot.Geometry.summable_betaSeries_of_linear_bound (C := 1) hβ
    (u := LambertDigits.Pisot.Transfer.evenCoefficientLift LambertDigits.Pisot.Transfer.oddDivisorSum)
    (fun n _ => by simpa only [one_mul] using evenCoefficientLift_oddDivisorSum_abs_le n)
  have hh : LambertDigits.Pisot.Geometry.betaSeries β oddTau +
      LambertDigits.Pisot.Geometry.betaSeries β (LambertDigits.Pisot.Transfer.evenCoefficientLift LambertDigits.Pisot.Transfer.oddDivisorSum) =
        LambertDigits.Pisot.Geometry.betaSeries β LambertDigits.Pisot.Transfer.oddDivisorSum := by
    simp only [LambertDigits.Pisot.Geometry.betaSeries_eq_tsum_succ]
    rw [← ho.tsum_add he]
    apply tsum_congr
    intro n
    rw [← add_div, ← Int.cast_add, oddTau_add_even_oddDivisorSum]
  rw [LambertDigits.Pisot.Transfer.betaSeries_evenCoefficientLift] at hh
  exact eq_sub_iff_add_eq.mpr hh

theorem hasSum_betaSeries_h {β : ℝ} (hβ : 1 < β) :
    HasSum (fun n : ℕ => (h (n + 1) : ℝ) / β ^ (n + 1))
      (LambertDigits.Pisot.Geometry.betaSeries β h) :=
  LambertDigits.Pisot.Transfer.hasSum_betaSeries_of_prefix_bound (C := 1) hβ h
    (fun N => by simpa only [one_mul] using h_abs_prefix_le N)

theorem hasSum_betaSeries_hOdd {β : ℝ} (hβ : 1 < β) :
    HasSum (fun n : ℕ => (hOdd (n + 1) : ℝ) / β ^ (n + 1))
      (LambertDigits.Pisot.Geometry.betaSeries β hOdd) :=
  LambertDigits.Pisot.Transfer.hasSum_betaSeries_of_prefix_bound (C := 1) hβ hOdd
    (fun N => by simpa only [one_mul] using hOdd_abs_prefix_le N)

theorem hasSum_betaSeries_hEven {β : ℝ} (hβ : 1 < β) :
    HasSum (fun n : ℕ => (hEven (n + 1) : ℝ) / β ^ (n + 1))
      (LambertDigits.Pisot.Geometry.betaSeries β hEven) :=
  LambertDigits.Pisot.Transfer.hasSum_betaSeries_of_prefix_bound (C := 1) hβ hEven
    (fun N => by simpa only [one_mul] using hEven_abs_prefix_le N)

theorem hEven_eq_evenCoefficientLift :
    hEven = LambertDigits.Pisot.Transfer.evenCoefficientLift h := by
  funext n
  exact hEven_eq_doubling n

theorem betaSeries_hEven (β : ℝ) :
    LambertDigits.Pisot.Geometry.betaSeries β hEven = LambertDigits.Pisot.Geometry.betaSeries (β ^ 2) h := by
  rw [hEven_eq_evenCoefficientLift, LambertDigits.Pisot.Transfer.betaSeries_evenCoefficientLift]

theorem betaSeries_hOdd {β : ℝ} (hβ : 1 < β) :
    LambertDigits.Pisot.Geometry.betaSeries β hOdd =
      LambertDigits.Pisot.Geometry.betaSeries β h - LambertDigits.Pisot.Geometry.betaSeries (β ^ 2) h := by
  have hh : LambertDigits.Pisot.Geometry.betaSeries β hOdd + LambertDigits.Pisot.Geometry.betaSeries β hEven =
      LambertDigits.Pisot.Geometry.betaSeries β h := by
    simp only [LambertDigits.Pisot.Geometry.betaSeries_eq_tsum_succ]
    rw [← (hasSum_betaSeries_hOdd hβ).summable.tsum_add
      (hasSum_betaSeries_hEven hβ).summable]
    apply tsum_congr
    intro n
    rw [← add_div, ← Int.cast_add, hOdd_add_hEven]
  rw [betaSeries_hEven] at hh
  exact eq_sub_iff_add_eq.mpr hh

/-- The literal positive even index associated with a positive index. -/
def doublePNat (n : ℕ+) : ℕ+ := ⟨2 * (n : ℕ), by have := n.pos; omega⟩

theorem doublePNat_injective : Function.Injective doublePNat := by
  intro m n heq
  apply Subtype.ext
  change (m : ℕ) = (n : ℕ)
  have hh := congrArg (fun k : ℕ+ => (k : ℕ)) heq
  change 2 * (m : ℕ) = 2 * (n : ℕ) at hh
  omega

/-- Exact zero-extension reindexing. The convergence of f is not needed. -/
theorem tsum_even_pnat (f : ℕ+ → ℝ) :
    (∑' n : ℕ+, if Even (n : ℕ) then f n else 0) =
      ∑' n : ℕ+, f (doublePNat n) := by
  classical
  let F : ℕ+ → ℝ := fun n => if Even (n : ℕ) then f n else 0
  have hs : Function.support F ⊆ Set.range doublePNat := by
    intro n hn
    have he : Even (n : ℕ) := by
      by_contra hne
      exact hn (by simp [F, hne])
    have hd := he.two_dvd
    refine ⟨⟨(n : ℕ) / 2, Nat.div_pos (Nat.le_of_dvd n.pos hd) (by norm_num)⟩, ?_⟩
    apply Subtype.ext
    exact Nat.mul_div_cancel' hd
  calc
    _ = ∑' n : ℕ+, F n := rfl
    _ = ∑' n : ℕ+, F (doublePNat n) :=
      (doublePNat_injective.tsum_eq hs).symm
    _ = _ := by
      apply tsum_congr
      intro n
      exact if_pos (even_two_mul (n : ℕ))

theorem summable_even_pnat {f : ℕ+ → ℝ} (hf : Summable f) :
    Summable (fun n : ℕ+ => if Even (n : ℕ) then f n else 0) := by
  apply (hf.indicator {n : ℕ+ | Even (n : ℕ)}).congr
  intro n
  simp only [Set.indicator_apply, Set.mem_setOf_eq]

theorem summable_parity_piecewise {f g : ℕ+ → ℝ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun n : ℕ+ => if Even (n : ℕ) then f n else g n) := by
  apply (((summable_even_pnat hf).add hg).sub (summable_even_pnat hg)).congr
  intro n
  by_cases hn : Even (n : ℕ) <;> simp [hn]

/-- An absolutely convergent even/odd split, with the actual doubled indices. -/
theorem tsum_parity_piecewise {f g : ℕ+ → ℝ}
    (hf : Summable f) (hg : Summable g) :
    (∑' n : ℕ+, if Even (n : ℕ) then f n else g n) =
      (∑' n : ℕ+, f (doublePNat n)) + (∑' n : ℕ+, g n) -
        (∑' n : ℕ+, g (doublePNat n)) := by
  have hfe := summable_even_pnat hf
  have hge := summable_even_pnat hg
  calc
    _ = ∑' n : ℕ+, (((if Even (n : ℕ) then f n else 0) + g n) -
        (if Even (n : ℕ) then g n else 0)) := by
      apply tsum_congr
      intro n
      by_cases hn : Even (n : ℕ) <;> simp [hn]
    _ = ((∑' n : ℕ+, if Even (n : ℕ) then f n else 0) + (∑' n : ℕ+, g n)) -
        (∑' n : ℕ+, if Even (n : ℕ) then g n else 0) := by
      rw [(hfe.add hg).tsum_sub hge, hfe.tsum_add hg]
    _ = _ := by rw [tsum_even_pnat, tsum_even_pnat]

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.oddTau_add_even_oddDivisorSum
#print axioms LambertDigits.NumberFields.Quadratic.betaSeries_oddTau_eq_difference
#print axioms LambertDigits.NumberFields.Quadratic.hasSum_betaSeries_h
#print axioms LambertDigits.NumberFields.Quadratic.hasSum_betaSeries_hOdd
#print axioms LambertDigits.NumberFields.Quadratic.hasSum_betaSeries_hEven
#print axioms LambertDigits.NumberFields.Quadratic.betaSeries_hEven
#print axioms LambertDigits.NumberFields.Quadratic.betaSeries_hOdd
#print axioms LambertDigits.NumberFields.Quadratic.tsum_even_pnat
#print axioms LambertDigits.NumberFields.Quadratic.tsum_parity_piecewise
