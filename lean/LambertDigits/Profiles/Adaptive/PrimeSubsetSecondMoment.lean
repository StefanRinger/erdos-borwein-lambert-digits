import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimeDivisorVariance
import LambertDigits.Profiles.Adaptive.OmegaExcessSecondMoment

/-! # Finite prime-count moments and genuine point-mass transport

General remainder-moment estimates. No profile regularity,
model independence, or original concluding framework is imported.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:window (Lemma F.31(b)), the finite prime-count moment bound.
-/
theorem intervalMeanEqSumDiv (X : ℕ) (hX : 0 < X) (F : ℤ → ℝ) :
    (LambertDigits.Averages.intervalSample 1 ((X : ℤ) + 1) (by omega)).mean F =
      (∑ k ∈ Finset.Ico (1 : ℤ) ((X : ℤ) + 1), F k) / (X : ℝ) := by
  have hcard : (Finset.Ico (1 : ℤ) ((X : ℤ) + 1)).card = X := by
    rw [Int.card_Ico]
    simp only [add_sub_cancel_right, Int.toNat_natCast]
  simp only [LambertDigits.Averages.Sample.mean, LambertDigits.Averages.intervalSample,
    LambertDigits.Averages.Sample.uniformOn, hcard, one_div, ← Finset.mul_sum]
  ring

def primeSubsetCount (P : Finset ℕ) (n : ℤ) : ℝ :=
  primeDivisorSum P (fun _ => 1) n

def primeSubsetMass (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, (1 : ℝ) / p

/-- Paper: lem:window (Lemma F.31(b)), the finite prime-count moment bound.
-/
theorem primeSubsetCountNonneg (P : Finset ℕ) (n : ℤ) :
    0 ≤ primeSubsetCount P n := by
  unfold primeSubsetCount primeDivisorSum
  apply sum_nonneg
  intro p _hp
  split_ifs <;> norm_num

/-- Paper: lem:window (Lemma F.31(b)), the finite prime-count moment bound.
-/
theorem primeSubsetMassNonneg (P : Finset ℕ) :
    0 ≤ primeSubsetMass P :=
  sum_nonneg (fun p _ => by positivity)

/-- Paper: lem:window (Lemma F.31(b)), the finite prime-count moment bound.
-/
theorem primeSubsetCountEqCardFilter (P : Finset ℕ) (n : ℤ) :
    primeSubsetCount P n =
      ((P.filter (fun p : ℕ => (p : ℤ) ∣ n)).card : ℝ) := by
  simp only [primeSubsetCount, primeDivisorSum, one_mul, ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one]

/-- Paper: lem:window (Lemma F.31(b)), the finite prime-count moment bound.
-/
theorem primeSubsetCountUniformMean
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) (hX : 0 < X)
    (hcard : (P.card : ℝ) ≤ X) :
    (intervalSample 1 ((X : ℤ) + 1) (by omega)).mean (primeSubsetCount P) ≤
      primeSubsetMass P + 1 := by
  let S := intervalSample 1 ((X : ℤ) + 1) (by omega)
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hpmean (p : ℕ) (hp : p ∈ P) :
      S.mean (fun k => if (p : ℤ) ∣ k then 1 else 0) ≤
        1 / (p : ℝ) + 1 / (X : ℝ) := by
    have hraw := intervalSample_mean_dvd 1 ((X : ℤ) + 1) (by omega)
      1 p 0 (hP p hp).pos (by simp)
    have h : |S.mean (fun k => if (p : ℤ) ∣ k then 1 else 0) -
        1 / (p : ℝ)| ≤ 1 / (X : ℝ) := by
      simpa only [S, Nat.cast_one, one_mul, add_zero, Int.cast_add,
        Int.cast_natCast, Int.cast_one, add_sub_cancel_right] using hraw
    linarith [(abs_le.mp h).2]
  have hratio : (P.card : ℝ) / (X : ℝ) ≤ 1 :=
    (div_le_one hXr).mpr hcard
  change S.mean (primeSubsetCount P) ≤ _
  calc
    _ = ∑ p ∈ P, S.mean (fun k => if (p : ℤ) ∣ k then 1 else 0) := by
      change S.mean (fun k => ∑ p ∈ P,
        (1 : ℝ) * (if (p : ℤ) ∣ k then 1 else 0)) = _
      simpa only [one_mul] using
        S.mean_sum P (fun p k => if (p : ℤ) ∣ k then (1 : ℝ) else 0)
    _ ≤ ∑ p ∈ P, (1 / (p : ℝ) + 1 / (X : ℝ)) := sum_le_sum hpmean
    _ = primeSubsetMass P + (P.card : ℝ) / (X : ℝ) := by
      simp only [primeSubsetMass, sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    _ ≤ primeSubsetMass P + 1 := add_le_add le_rfl hratio

/-- Paper: lem:window (Lemma F.31(b)), the finite prime-count moment bound.
-/
theorem primeSubsetCountUniformSecondMoment
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) (hX : 0 < X)
    (hcard : (P.card : ℝ) ^ 2 ≤ X) :
    (intervalSample 1 ((X : ℤ) + 1) (by omega)).mean
      (fun k => primeSubsetCount P k ^ 2) ≤
        primeSubsetMass P ^ 2 + 3 * primeSubsetMass P + 6 := by
  let S := intervalSample 1 ((X : ℤ) + 1) (by omega)
  have hcard1 : (P.card : ℝ) ≤ X := by
    have hle : (P.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) P.card
    exact hle.trans hcard
  have hm := primeSubsetCountUniformMean P hP X hX hcard1
  have hm0 : 0 ≤ S.mean (primeSubsetCount P) :=
    S.mean_nonneg _ (fun k _ => primeSubsetCountNonneg P k)
  have hm2 : (S.mean (primeSubsetCount P)) ^ 2 ≤
      (primeSubsetMass P + 1) ^ 2 :=
    pow_le_pow_left₀ hm0 hm 2
  have hraw := variance_primeDivisorSum_le_add_five
    1 ((X : ℤ) + 1) (by omega) 1 0 P (fun _ => 1)
    (by norm_num : (0 : ℝ) ≤ 1) hP (by intro p hp; simp)
    (by intro p hp; norm_num)
    (by simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one,
      add_sub_cancel_right] using hcard)
  have hv : S.variance (primeSubsetCount P) ≤ primeSubsetMass P + 5 := by
    change S.variance (fun k => primeDivisorSum P (fun _ => 1) k) ≤ _
    simpa only [S, primeSubsetCount, primeSubsetMass,
      Nat.cast_one, one_mul, add_zero, one_pow] using hraw
  have hid := S.variance_eq_mean_sq_sub (primeSubsetCount P)
  change S.mean (fun k => primeSubsetCount P k ^ 2) ≤ _
  nlinarith

/-- Paper: lem:window (Lemma F.31(b)), the finite prime-count moment bound.
-/
theorem meanUnderPointMasses {ι : Type*} (S : Sample ι) (m : ι → ℤ)
    (X : ℕ) (hX : 0 < X) (A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ i ∈ S.s, m i ∈ Ico (1 : ℤ) ((X : ℤ) + 1))
    (hmass : ∀ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1), S.law m k ≤ A / (X : ℝ))
    (F : ℤ → ℝ) (hF : ∀ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1), 0 ≤ F k) :
    S.mean (fun i => F (m i)) ≤
      A * (intervalSample 1 ((X : ℤ) + 1) (by omega)).mean F := by
  have hsub : S.s.image m ⊆ Ico (1 : ℤ) ((X : ℤ) + 1) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact hm i hi
  calc
    _ = ∑ k ∈ S.s.image m, S.law m k * F k := (S.sum_law_mul m F).symm
    _ ≤ ∑ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1), S.law m k * F k :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun k hk _ => mul_nonneg (S.law_nonneg m k) (hF k hk))
    _ ≤ ∑ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1), (A / (X : ℝ)) * F k :=
      sum_le_sum (fun k hk => mul_le_mul_of_nonneg_right (hmass k hk) (hF k hk))
    _ = A * (intervalSample 1 ((X : ℤ) + 1) (by omega)).mean F := by
      rw [intervalMeanEqSumDiv X hX, ← mul_sum]
      ring

/-- Paper: lem:window (Lemma F.31(b)), the finite prime-count moment bound.
-/
theorem primeSubsetCountSecondMomentUnderPointMasses
    {ι : Type*} (S : Sample ι) (m : ι → ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) (hX : 0 < X)
    (hcard : (P.card : ℝ) ^ 2 ≤ X) (A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ i ∈ S.s, m i ∈ Ico (1 : ℤ) ((X : ℤ) + 1))
    (hmass : ∀ k ∈ Ico (1 : ℤ) ((X : ℤ) + 1), S.law m k ≤ A / (X : ℝ)) :
    S.mean (fun i => primeSubsetCount P (m i) ^ 2) ≤
      A * (primeSubsetMass P ^ 2 + 3 * primeSubsetMass P + 6) :=
  (meanUnderPointMasses S m X hX A hA hm hmass
    (fun k => primeSubsetCount P k ^ 2) (fun k _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left
        (primeSubsetCountUniformSecondMoment P hP X hX hcard) hA)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.intervalMeanEqSumDiv
#print axioms LambertDigits.Profiles.Adaptive.primeSubsetCountNonneg
#print axioms LambertDigits.Profiles.Adaptive.primeSubsetMassNonneg
#print axioms LambertDigits.Profiles.Adaptive.primeSubsetCountEqCardFilter
#print axioms LambertDigits.Profiles.Adaptive.primeSubsetCountUniformMean
#print axioms LambertDigits.Profiles.Adaptive.primeSubsetCountUniformSecondMoment
#print axioms LambertDigits.Profiles.Adaptive.meanUnderPointMasses
#print axioms LambertDigits.Profiles.Adaptive.primeSubsetCountSecondMomentUnderPointMasses
